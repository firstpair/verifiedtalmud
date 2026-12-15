import VerifiedTalmud.Catalog
/-! 127a:9–10. “After its kinds” adds the arod, the nefilim and the salamander to the lizard: four in all. The flags mark creatures in the sea and on land. Rabbi Akiva marvels that God has creatures that grow in the sea and others on land, each with its counterpart. -/
namespace Talmud.LizardAndItsKinds
open Catalog

def paragraph9 : List String := ["ת\"ר", "(ויקרא", "יא,", "כט)", "הצב", "למינהו", "להביא", "הערוד", "וכן", "הנפילים", "וסלמנדרא"]
def paragraph10 : List String := ["וכשהיה", "ר\"ע", "מגיע", "לפסוק", "זה", "אומר", "(תהלים", "קד,", "כד)", "מה", "רבו", "מעשיך", "ה'", "יש", "לך", "בריות", "גדלות", "בים", "ויש", "לך", "בריות", "גדלות", "ביבשה", "שבים", "אילמלי", "עולות", "ביבשה", "מיד", "מתות", "שביבשה", "אילמלי", "יורדות", "לים", "מיד", "מתות"]

def words : List String := paragraph9 ++ paragraph10
abbrev included (lizard arod nefilim salamander : Nat) : Nat := lizard + arod + nefilim + salamander
abbrev creaturesBoth (inSea onLand : Bool) : Bool := inSea && onLand

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 12).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 5 = ["להביא", "הערוד", "וכן", "הנפילים", "וסלמנדרא"]) ∧
    (s = 1 → included 1 1 1 s = 4) := by
  refine ⟨by decide, ?_⟩
  unfold included
  omega

theorem consequence (l : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 24).take 5 = ["יש", "לך", "בריות", "גדלות", "בים"]) ∧
    (creaturesBoth true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LizardAndItsKinds
