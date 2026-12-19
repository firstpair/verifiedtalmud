import VerifiedTalmud.Catalog
/-! 63b:4, 63b:5. Rabbi Yehuda’s meat example and his son Rabbi Yosei’s garlic example use the customary meal. If the meal precedes the end of the named occasion, the intervening time is already free. For this gift of wheat and wine, take honoring the recipient to be the sole purpose. The recipient may identify refusal as that honor, so failure to take the gift need not leave the condition unmet. -/
namespace Talmud.MealsAndHonorInVows
open Catalog

def paragraph4 : List String := ["אמר", "קונם", "בשר", "שאיני", "טועם", "עד", "שיהא", "הצום", "אינו", "אסור", "אלא", "עד", "לילי", "צום", "שלא", "נתכוון", "זה", "אלא", "עד", "שעה", "שדרך", "בני", "אדם", "לאכול", "בשר", "ר'", "יוסי", "בנו", "אומר", "קונם", "שום", "שאני", "טועם", "עד", "שתהא", "שבת", "אינו", "אסור", "אלא", "עד", "לילי", "שבת", "שלא", "נתכוון", "זה", "אלא", "עד", "שעה", "שדרך", "בני", "אדם", "לאכול", "בשום"]
def paragraph5 : List String := ["האומר", "לחבירו", "קונם", "שאני", "נהנה", "לך", "אם", "אין", "את", "בא", "ונוטל", "לבניך", "כור", "אחד", "של", "חטין", "ושתי", "חביות", "של", "יין", "הרי", "זה", "יכול", "להפר", "את", "נדרו", "שלא", "ע\"פ", "חכם", "ויאמר", "לו", "כלום", "אמרת", "אלא", "מפני", "כבודי", "זהו", "כבודי"]

def words : List String := paragraph4 ++ paragraph5
def context63bp3 : List String := ["מתני׳", "ר'", "יהודה", "אומר", "קונם", "יין", "שאיני", "טועם", "עד", "שיהא", "הפסח", "לא", "נתכוון", "זה", "אלא", "עד", "ליל", "פסח", "עד", "שעה", "שדרך", "בני", "אדם", "לשתות", "יין"]
def context63bp4 : List String := ["אמר", "קונם", "בשר", "שאיני", "טועם", "עד", "שיהא", "הצום", "אינו", "אסור", "אלא", "עד", "לילי", "צום", "שלא", "נתכוון", "זה", "אלא", "עד", "שעה", "שדרך", "בני", "אדם", "לאכול", "בשר", "ר'", "יוסי", "בנו", "אומר", "קונם", "שום", "שאני", "טועם", "עד", "שתהא", "שבת", "אינו", "אסור", "אלא", "עד", "לילי", "שבת", "שלא", "נתכוון", "זה", "אלא", "עד", "שעה", "שדרך", "בני", "אדם", "לאכול", "בשום"]
def restricted (customary now : Nat) := decide (now < customary)
def unsatisfied (accepted honorMet : Bool) := !(accepted || honorMet)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context63bp3.drop 1).take 3 = ["ר'", "יהודה", "אומר"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((context63bp4.drop 25).take 4 = ["ר'", "יוסי", "בנו", "אומר"]) else
  false

theorem meal (meal t finish : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 11).take 3 = ["עד", "לילי", "צום"] ∧
     (words.drop 39).take 3 = ["עד", "לילי", "שבת"]) ∧
    (meal ≤ t → t < finish → restricted meal t = false ∧ restricted finish t = true) := by
  refine ⟨by decide, ?_⟩
  simp [restricted]
  omega

theorem recipient (met : Bool) :
    ((words.drop 84).take 7 = ["כלום", "אמרת", "אלא", "מפני", "כבודי", "זהו", "כבודי"]) ∧
    (unsatisfied false met = true ↔ met = false) := by
  refine ⟨by decide, ?_⟩
  cases met <;> decide

end Talmud.MealsAndHonorInVows
