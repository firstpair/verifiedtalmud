import VerifiedTalmud.Catalog
/-! 16b:16–17. The first flag marks that the circumcised were mentioned first, the second intent for uncircumcised people. On Aḥerim’s view, naming the circumcised first keeps the offering valid. The first flag marks an act that sanctifies, the second one that permits. The slaughter sanctifies the blood, and an act that comes to sanctify is like one that comes to permit. -/
namespace Talmud.ToSanctifyIsLikeToPermit
open Catalog

def paragraph16 : List String := ["מתיב", "רב", "שימי", "בר", "אשי", "אחרים", "אומרים", "הקדים", "מולים", "לערלים", "כשר", "הקדים", "ערלים", "למולים", "פסול"]
def paragraph17 : List String := ["וקיי\"ל", "דבחצי", "מתיר", "פליג", "א\"ל", "מי", "סברת", "דם", "בצואר", "בהמה", "קדוש", "דם", "סכין", "מקדשא", "ליה", "והבא", "לקדש", "כבא", "להתיר", "דמי"]

def words : List String := paragraph16 ++ paragraph17
abbrev pesachValid (circumcisedFirst uncircumcisedIntended : Bool) : Bool := circumcisedFirst || !uncircumcisedIntended
abbrev likePermitting (sanctifies permits : Bool) : Bool := sanctifies || permits

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 1).take 4 = ["רב", "שימי", "בר", "אשי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 7).take 8 = ["הקדים", "מולים", "לערלים", "כשר", "הקדים", "ערלים", "למולים", "פסול"]) ∧
    (pesachValid true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 30).take 5 = ["והבא", "לקדש", "כבא", "להתיר", "דמי"]) ∧
    (likePermitting true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ToSanctifyIsLikeToPermit
