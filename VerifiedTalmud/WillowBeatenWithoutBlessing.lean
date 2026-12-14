import VerifiedTalmud.Catalog
/-! 44b:5. The first flag marks a binding obligation, the second a custom of the prophets; for a custom no blessing is said. Aivu and Ḥizkiya, Rav’s grandsons, and Rabbi Elazar bar Tzadok (abbreviated) are not checked: the first two have no catalog entry. Only for an obligation that is not merely the prophets’ custom. -/
namespace Talmud.WillowBeatenWithoutBlessing
open Catalog

def words : List String := ["אמר", "אייבו", "הוה", "קאימנא", "קמיה", "דר\"א", "בר", "צדוק", "ואייתי", "ההוא", "גברא", "ערבה", "קמיה", "שקיל", "חביט", "חביט", "ולא", "בריך", "קסבר", "מנהג", "נביאים", "הוא", "אייבו", "וחזקיה", "בני", "ברתיה", "דרב", "אייתו", "ערבה", "לקמיה", "דרב", "חביט", "חביט", "ולא", "בריך", "קא", "סבר", "מנהג", "נביאים", "הוא"]

abbrev blessesWillow (obligation prophetsCustom : Bool) : Bool := obligation && !prophetsCustom

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 26).take 1 = ["דרב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 13).take 5 = ["שקיל", "חביט", "חביט", "ולא", "בריך"]) ∧
    (blessesWillow false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 18).take 4 = ["קסבר", "מנהג", "נביאים", "הוא"]) ∧
    (blessesWillow o c = true ↔ (o = true ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> decide

end Talmud.WillowBeatenWithoutBlessing
