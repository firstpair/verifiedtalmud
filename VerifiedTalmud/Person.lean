namespace Talmud

/-- The stable key in the bilingual name index. Editorial identity is external to proofs. -/
structure Person where
  slug : String
  deriving DecidableEq, Repr

namespace Person
def meir : Person := ⟨"rabbi-meir"⟩
def yehuda : Person := ⟨"rabbi-yehudah-b-ilai"⟩
def tarfon : Person := ⟨"rabbi-tarfon"⟩
def miriam : Person := ⟨"miriam"⟩
def gamliel : Person := ⟨"rabban-gamliel"⟩
def eliezer : Person := ⟨"rabbi-eliezer-b-hyrcanus"⟩
def akiva : Person := ⟨"rabbi-akiva"⟩
def hillel : Person := ⟨"hillel"⟩
def shammai : Person := ⟨"shammai"⟩
end Person
end Talmud
