import VerifiedTalmud.Catalog
/-! 82b:17–18. The first flag marks acute mourning, the second Rabbi Nehemya’s view. He says it was burned because of acute mourning. The first flag marks a defect in the offering itself, the second one that only bars the owners. Acute mourning is like a disqualification after sprinkling, affecting only the owners, so it should not require burning at once. The English names Rabbi Yohanan here; the Hebrew does not. -/
namespace Talmud.AaronsSinOfferingBurnedForMourning
open Catalog

def paragraph17 : List String := ["ר'", "נחמיה", "מאי", "היא", "דתניא", "ר'", "נחמיה", "אומר", "מפני", "אנינות", "נשרפה", "זו", "לכך", "נאמר", "(ויקרא", "י,", "יט)", "כאלה"]
def paragraph18 : List String := ["והא", "אנינות", "כלאחר", "זריקה", "הויא", "וכי", "אשתרוף", "לאלתר", "(נשתרוף)"]

def words : List String := paragraph17 ++ paragraph18
abbrev burnedForMourning (mourning nehemyaView : Bool) : Bool := mourning && nehemyaView
abbrev burnAtOnce (intrinsicDefect ownersOnly : Bool) : Bool := intrinsicDefect && !ownersOnly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 5).take 3 = ["ר'", "נחמיה", "אומר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 8).take 4 = ["מפני", "אנינות", "נשרפה", "זו"]) ∧
    (burnedForMourning true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 18).take 5 = ["והא", "אנינות", "כלאחר", "זריקה", "הויא"]) ∧
    (burnAtOnce d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AaronsSinOfferingBurnedForMourning
