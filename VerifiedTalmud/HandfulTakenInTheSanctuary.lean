import VerifiedTalmud.Catalog
/-! 63a:3–4. The flags mark that the handful was taken in the courtyard and in the Sanctuary. Rabbi Elazar (ben Pedat, the plain Amora): taken in the Sanctuary it is valid, as with removing the spoons of frankincense. Same flags. The baraita reads “from there” as the place where a non-priest’s feet stand, which excludes the Sanctuary. -/
namespace Talmud.HandfulTakenInTheSanctuary
open Catalog

def paragraph3 : List String := ["גמ׳", "א\"ר", "אלעזר", "מנחה", "שנקמצה", "בהיכל", "כשירה", "שכן", "מצינו", "בסילוק", "בזיכין"]
def paragraph4 : List String := ["מתיב", "רבי", "ירמיה", "(ויקרא", "ב,", "ב)", "וקמץ", "משם", "ממקום", "שרגלי", "הזר", "עומדות"]

def words : List String := paragraph3 ++ paragraph4
abbrev handfulValid (courtyard sanctuary : Bool) : Bool := courtyard || sanctuary
abbrev wherePlainFeetStand (courtyard sanctuary : Bool) : Bool := courtyard && !sanctuary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 12).take 2 = ["רבי", "ירמיה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 4 = ["מנחה", "שנקמצה", "בהיכל", "כשירה"]) ∧
    (handfulValid c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 19).take 4 = ["ממקום", "שרגלי", "הזר", "עומדות"]) ∧
    (wherePlainFeetStand c s = true → s = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.HandfulTakenInTheSanctuary
