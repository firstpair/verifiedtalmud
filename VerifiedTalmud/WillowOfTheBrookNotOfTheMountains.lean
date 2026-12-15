import VerifiedTalmud.Catalog
/-! 34a:3–4. The first flag says the branch grows by water, the second that it is the mountain tzaftzafa. The tzaftzafa growing among the mountains is excluded; the brook willow is fit. Rabbi Zeira cites the verse, Abaye objects that its second half may only explain the first, and Rabbi Abbahu explains the verse as God’s words about Israel; the list records that order. The willow rule itself is unchanged. -/
namespace Talmud.WillowOfTheBrookNotOfTheMountains
open Catalog

def paragraph3 : List String := ["ת\"ר", "ערבי", "נחל", "הגדילות", "על", "הנחל", "פרט", "לצפצפה", "הגדילה", "בין", "ההרים", "א\"ר", "זירא", "מאי", "קראה", "(יחזקאל", "יז,", "ה)", "קח", "על", "מים", "רבים", "צפצפה", "שמו"]
def paragraph4 : List String := ["א\"ל", "אביי", "ודילמא", "פרושי", "קא", "מפרש", "קח", "על", "מים", "רבים", "ומאי", "ניהו", "צפצפה", "א\"כ", "מאי", "שמו", "א\"ר", "אבהו", "אמר", "הקב\"ה", "אני", "אמרתי", "שיהו", "ישראל", "לפני", "כקח", "על", "מים", "רבים", "ומאי", "ניהו", "ערבה", "והן", "שמו", "עצמן", "כצפצפה", "שבהרים"]

def words : List String := paragraph3 ++ paragraph4
abbrev fitWillow (byBrook mountain : Bool) : Bool := byBrook && !mountain
abbrev speakers : List Person := [«rav-zera», «abaye», «rabbi-abahu»]

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 12).take 3 = ["זירא", "מאי", "קראה"]) else
  if p = «abaye» then decide ((words.drop 25).take 2 = ["אביי", "ודילמא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 41).take 2 = ["אבהו", "אמר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 6).take 5 = ["פרט", "לצפצפה", "הגדילה", "בין", "ההרים"]) ∧
    (fitWillow b true = false ∧ fitWillow true false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 44).take 9 = ["אני", "אמרתי", "שיהו", "ישראל", "לפני", "כקח", "על", "מים", "רבים"]) ∧
    (speakers.length = 3 ∧ speakers.head? = some «rav-zera» ∧ speakers.getLast? = some «rabbi-abahu» ∧ fitWillow false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WillowOfTheBrookNotOfTheMountains
