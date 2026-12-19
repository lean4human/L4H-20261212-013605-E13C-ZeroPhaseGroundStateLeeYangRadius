import Target
import AssembledDisproof

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  obtain ⟨ψ, z, hground, hinside, hzero⟩ := EPRCertificate.ground_with_zero
  intro h
  unfold wishpool_target_prop at h
  obtain ⟨_, hexact⟩ := h 6 (by decide) EPRCertificate.graph
    EPRCertificate.connected (1 / 2) (by norm_num) (by norm_num) ψ
    (by simpa only [EPRCertificate.isGroundState, EPRCertificate.isEigenvector,
      EPRCertificate.hamiltonianEntry, EPRCertificate.amplitudeOfEdge] using hground)
  have hnonzero := (hexact (by norm_num)).1 z hinside
  exact hnonzero hzero
