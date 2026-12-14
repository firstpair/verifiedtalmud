import VerifiedTalmud.Catalog
/-! 13a:17–18. Level 0 is any person, 1 one owed honor, 2 one who is feared. The flag marks the middle of a section as against the breaks between sections. With the same levels, Rabbi Yehuda lets one answer one owed honor in the middle of a section and anyone between sections. -/
namespace Talmud.GreetingDuringShema
open Catalog

def paragraph17 : List String := ["בפרקים", "שואל", "מפני", "הכבוד", "ומשיב", "ובאמצע", "שואל", "מפני", "היראה", "ומשיב", "דברי", "ר'", "מאיר"]
def paragraph18 : List String := ["ר'", "יהודה", "אומר", "באמצע", "שואל", "מפני", "היראה", "ומשיב", "מפני", "הכבוד", "ובפרקים", "שואל", "מפני", "הכבוד", "ומשיב", "שלום", "לכל", "אדם"]

def words : List String := paragraph17 ++ paragraph18
abbrev meirMayInitiate (inMiddle : Bool) (level : Nat) : Bool := decide ((if inMiddle then 2 else 1) ≤ level)
abbrev yehudaMayRespond (inMiddle : Bool) (level : Nat) : Bool := decide ((if inMiddle then 1 else 0) ≤ level)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 10).take 3 = ["דברי", "ר'", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 4 = ["ר'", "יהודה", "אומר", "באמצע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 9 = ["בפרקים", "שואל", "מפני", "הכבוד", "ומשיב", "ובאמצע", "שואל", "מפני", "היראה"]) ∧
    (meirMayInitiate true 1 = false ∧ meirMayInitiate true 2 = true ∧ meirMayInitiate false 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 15 = ["באמצע", "שואל", "מפני", "היראה", "ומשיב", "מפני", "הכבוד", "ובפרקים", "שואל", "מפני", "הכבוד", "ומשיב", "שלום", "לכל", "אדם"]) ∧
    (yehudaMayRespond true 1 = true ∧ yehudaMayRespond true 0 = false ∧ yehudaMayRespond false 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GreetingDuringShema
