import VerifiedTalmud.Catalog
/-! 16a:5. Four tannaim are considered and all four are excluded. Rabbi Yosei is the tanna Rabbi Yosei ben Ḥalafta and Rabbi Natan the tanna Rabbi Natan. Each flag says the mishna follows Rabbi Meir, Rabbi Yehuda, Rabbi Yosei or Rabbi Natan respectively. The Gemara says it follows none of them, so the schedule fits only when all four flags are false. -/
namespace Talmud.MishnaFollowsNoneOfFourTannaim
open Catalog

def words : List String := ["מני", "מתני'", "לא", "ר\"מ", "ולא", "ר'", "יהודה", "ולא", "ר'", "יוסי", "ולא", "ר'", "נתן"]

abbrev attributionsLeft (candidates excluded : Nat) : Nat := candidates - excluded
abbrev anonymousMishna (meir yehuda yosei natan : Bool) : Bool := !(meir || yehuda || yosei || natan)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 8).take 2 = ["ר'", "יוסי"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 11).take 2 = ["ר'", "נתן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 4).take 9 = ["ולא", "ר'", "יהודה", "ולא", "ר'", "יוסי", "ולא", "ר'", "נתן"]) ∧
    (attributionsLeft 4 n = 0 → n ≥ 4) := by
  refine ⟨by decide, ?_⟩
  unfold attributionsLeft
  omega

theorem consequence (a b c d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 2).take 5 = ["לא", "ר\"מ", "ולא", "ר'", "יהודה"]) ∧
    (anonymousMishna a b c d = true ↔ (a = false ∧ b = false ∧ c = false ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.MishnaFollowsNoneOfFourTannaim
