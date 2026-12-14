import VerifiedTalmud.Catalog
/-! 14a:2–4. Impure food still in his mouth would meet teruma liquid he puts there and disqualify it; the first flag is impure food in the mouth, the second teruma in the mouth. People poured drawn water over themselves after immersing in foul cave water, and once this became fixed practice the Sages decreed. Rav Beivai is the catalog Rav Bivi; Rav Asi is left unnamed, since the catalog has two entries read Rav Asi. -/
namespace Talmud.EatersAndDrinkersOfImpurity
open Catalog

def paragraph2 : List String := ["אוכל", "אוכל", "ראשון", "ואוכל", "אוכל", "שני", "מ\"ט", "גזרו", "ביה", "רבנן", "טומאה", "דזימנין", "דאכיל", "אוכלין", "טמאין", "ושקיל", "משקין", "דתרומה", "ושדי", "לפומיה", "ופסיל", "להו"]
def paragraph3 : List String := ["שותה", "משקין", "טמאין", "מ\"ט", "גזרו", "ביה", "רבנן", "טומאה", "דזימנין", "דשתה", "משקין", "טמאין", "ושקיל", "אוכלין", "דתרומה", "ושדי", "לפומיה", "ופסיל", "להו", "היינו", "הך", "מהו", "דתימא", "הא", "שכיחי", "והא", "לא", "שכיחי", "קמ\"ל"]
def paragraph4 : List String := ["והבא", "ראשו", "ורובו", "במים", "שאובין", "מ\"ט", "גזרו", "ביה", "רבנן", "טומאה", "א\"ר", "ביבי", "אמר", "רב", "אסי", "שבתחלה", "היו", "טובלין", "במי", "מערות", "מכונסין", "וסרוחין", "והיו", "נותנין", "עליהן", "מים", "שאובין", "התחילו", "ועשאום", "קבע", "גזרו", "עליהם", "טומאה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev disqualifies (impureInMouth terumaInMouth : Bool) : Bool := impureInMouth && terumaInMouth
abbrev decreed (pouredDrawn madeFixed : Bool) : Bool := pouredDrawn && madeFixed

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi» then decide ((words.drop 62).take 2 = ["ביבי", "אמר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-bivi» = true ∧
     (words.drop 11).take 7 = ["דזימנין", "דאכיל", "אוכלין", "טמאין", "ושקיל", "משקין", "דתרומה"]) ∧
    (disqualifies true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (p f : Bool) :
    (inPassage «rav-bivi» = true ∧
     (words.drop 73).take 8 = ["והיו", "נותנין", "עליהן", "מים", "שאובין", "התחילו", "ועשאום", "קבע"]) ∧
    (decreed p f = true ↔ p = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

end Talmud.EatersAndDrinkersOfImpurity
