import VerifiedTalmud.Catalog
/-! 36a:5–6. The flags mark Rabbi Akiva’s view and that the etrog is unripe. Rabbi Akiva disqualifies it and the Sages declare it fit. The flags mark a swollen and a rotted etrog. On the Gemara’s reading either defect alone disqualifies it. -/
namespace Talmud.UnripeEtrog
open Catalog

def paragraph5 : List String := ["ת\"ש", "אתרוג", "תפוח", "סרוח", "כבוש", "שלוק", "כושי", "לבן", "ומנומר", "פסול", "אתרוג", "ככדור", "פסול", "ויש", "אומרים", "אף", "התיום", "אתרוג", "הבוסר", "ר\"ע", "פוסל", "וחכמים", "מכשירין", "גדלו", "בדפוס", "ועשאו", "כמין", "בריה", "אחרת", "פסול"]
def paragraph6 : List String := ["קתני", "מיהת", "תפוח", "סרוח", "מאי", "לאו", "תפוח", "מבחוץ", "וסרוח", "מבפנים", "לא", "אידי", "ואידי", "מבחוץ", "ולא", "קשיא", "הא", "דתפח", "אע\"ג", "דלא", "סרח", "הא", "דסרח", "אע\"ג", "דלא", "תפח"]

def words : List String := paragraph5 ++ paragraph6
abbrev etrogFit (akivaView unripe : Bool) : Bool := !(akivaView && unripe)
abbrev unfitByRot (swollen rotted : Bool) : Bool := swollen || rotted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 19).take 2 = ["ר\"ע", "פוסל"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 6 = ["אתרוג", "הבוסר", "ר\"ע", "פוסל", "וחכמים", "מכשירין"]) ∧
    (etrogFit true true = false ∧ etrogFit false u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (s r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 46).take 10 = ["הא", "דתפח", "אע\"ג", "דלא", "סרח", "הא", "דסרח", "אע\"ג", "דלא", "תפח"]) ∧
    (unfitByRot true r = true ∧ unfitByRot s true = true ∧ unfitByRot false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.UnripeEtrog
