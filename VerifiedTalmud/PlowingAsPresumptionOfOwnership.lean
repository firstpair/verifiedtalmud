import VerifiedTalmud.Catalog
/-! 36b:3–4. The flags mark plowing and a protest by the owner. Rav Ashi heard from the great men of the generation that it does; Rav Naḥman explains to Rav Beivai that no one keeps silent while another plows his land. The flags mark the agreement of the great men and plowing. He answered that Rabbi Aḥa and all the great men of the generation say plowing establishes presumption. Rabbi Aḥa is not linked: the catalog conflates him with Rav Aḥa. -/
namespace Talmud.PlowingAsPresumptionOfOwnership
open Catalog

def paragraph3 : List String := ["א\"ר", "אשי", "שאלית", "כל", "גדולי", "הדור", "ואמרו", "לי", "ניר", "הרי", "זה", "חזקה", "א\"ל", "רב", "ביבי", "לרב", "נחמן", "מאי", "טעמא", "דמ\"ד", "ניר", "הוי", "חזקה", "לא", "עביד", "איניש", "דכריבו", "ליה", "לארעיה", "ושתיק", "ומ\"ט", "דמ\"ד", "ניר", "לא", "הוי", "חזקה", "מימר", "אמר", "כל", "שיבא", "ושיבא", "דכרבו", "לעייל", "ביה"]
def paragraph4 : List String := ["שלחו", "ליה", "בני", "פום", "נהרא", "לרב", "נחמן", "בר", "רב", "חסדא", "ילמדנו", "רבינו", "נירא", "הוי", "חזקה", "או", "לא", "הוי", "חזקה", "אמר", "להו", "ר'", "אחא", "וכל", "גדולי", "הדור", "אמרי", "ניר", "הרי", "זה", "חזקה"]

def words : List String := paragraph3 ++ paragraph4
abbrev presumption (plowed protested : Bool) := plowed && !protested
abbrev answer (greatMen plowed : Bool) := greatMen && plowed

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["אשי", "שאלית"]) else
  if p = «rav-bivi» then decide ((words.drop 13).take 2 = ["רב", "ביבי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 15).take 3 = ["לרב", "נחמן", "מאי"]) else
  if p = «rav-nahman-b-hisda» then decide ((words.drop 49).take 5 = ["לרב", "נחמן", "בר", "רב", "חסדא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-bivi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-nahman-b-hisda» = true ∧
     (words.drop 8).take 4 = ["ניר", "הרי", "זה", "חזקה"]) ∧
    (presumption true false = true ∧ presumption p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-bivi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-nahman-b-hisda» = true ∧
     (words.drop 54).take 9 = ["ילמדנו", "רבינו", "נירא", "הוי", "חזקה", "או", "לא", "הוי", "חזקה"]) ∧
    (answer true p = p ∧ answer false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PlowingAsPresumptionOfOwnership
