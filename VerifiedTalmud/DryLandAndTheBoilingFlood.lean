import VerifiedTalmud.Catalog
/-! 113b:2–4. The first flag marks that the flood fell on Eretz Yisrael (Reish Lakish), the second that its scalding heat reached it (Rabbi Yoḥanan’s answer). Either explains the deaths. Rav Ḥisda: they sinned with heat and were judged with boiling water, so the heat alone could kill. -/
namespace Talmud.DryLandAndTheBoilingFlood
open Catalog

def paragraph2 : List String := ["איכא", "דאמרי", "איתיביה", "ר\"ל", "לרבי", "יוחנן", "איה", "מתי", "מבול", "איה", "מתי", "נבוכדנאצר", "מאי", "לאו", "מדהני", "הוו", "הני", "נמי", "הוו", "מידי", "אירי'", "הא", "כדאיתיה", "והא", "כדאיתיה"]
def paragraph3 : List String := ["איתיביה", "(בראשית", "ז,", "כב)", "מכל", "אשר", "בחרבה", "מתו", "בשלמא", "לדידי", "דאמינא", "ירד", "מבול", "לא\"י", "משום", "הכי", "מתו", "אלא", "לדידך", "אמאי", "מתו", "משום", "הבלא"]
def paragraph4 : List String := ["כדרב", "חסדא", "דאמר", "רב", "חסדא", "ברותחין", "קלקלו", "וברותחין", "נידונו", "דכתיב", "הכא", "(בראשית", "ח,", "א)", "וישוכו", "המים", "וכתיב", "התם", "(אסתר", "ז,", "י)", "וחמת", "המלך", "שככה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev diedInLand (floodThere boilingVapour : Bool) : Bool := floodThere || boilingVapour

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 1 = ["ר\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «rav-chisda» then decide ((words.drop 51).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 42).take 6 = ["אלא", "לדידך", "אמאי", "מתו", "משום", "הבלא"]) ∧
    (diedInLand true false = true ∧ diedInLand false true = true ∧ diedInLand false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 53).take 4 = ["ברותחין", "קלקלו", "וברותחין", "נידונו"]) ∧
    (diedInLand false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DryLandAndTheBoilingFlood
