import VerifiedTalmud.Catalog
/-! 71b:2–3. The first flag selects Rabbi Yoḥanan’s view, the second says he became aware of each eating separately. Rabbi Yoḥanan requires two; Reish Lakish one. The first flag says the second awareness came after atonement, the second selects Reish Lakish’s view. On his view a new offering is required only after atonement. -/
namespace Talmud.TwoOlivesOfFatAndSeparateAwareness
open Catalog

def paragraph2 : List String := ["איתמר", "אכל", "שני", "זיתי", "חלב", "בהעלם", "אחד", "ונודע", "לו", "על", "הראשון", "וחזר", "ונודע", "לו", "על", "השני", "ר'", "יוחנן", "אמר", "חייב", "שתים", "וריש", "לקיש", "אמר", "אינו", "חייב", "אלא", "אחת", "רבי", "יוחנן", "אמר", "חייב", "(ויקרא", "ד,", "ג)", "על", "חטאתו", "והביא", "וריש", "לקיש", "אמר", "פטור", "(ויקרא", "ד,", "כו)", "מחטאתו", "ונסלח", "לו"]
def paragraph3 : List String := ["וריש", "לקיש", "הכתיב", "על", "חטאתו", "והביא", "ההוא", "לאחר", "כפרה", "ולרבי", "יוחנן", "נמי", "הכתיב", "מחטאתו", "ונסלח", "לו", "הכא", "במאי", "עסקינן", "כגון", "שאכל", "כזית", "ומחצה", "ונודע", "לו", "על", "כזית", "וחזר", "ואכל", "כחצי", "זית", "אחר", "בהעלמו", "של", "שני", "מהו", "דתימא", "ליצטרפו", "קמ\"ל"]

def words : List String := paragraph2 ++ paragraph3
abbrev liableTwo (yochananView separateAwareness : Bool) := yochananView && separateAwareness
abbrev newOffering (afterAtonement lakishView : Bool) := afterAtonement || !lakishView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 4 = ["רבי", "יוחנן", "אמר", "חייב"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 21).take 4 = ["וריש", "לקיש", "אמר", "אינו"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 16).take 12 = ["ר'", "יוחנן", "אמר", "חייב", "שתים", "וריש", "לקיש", "אמר", "אינו", "חייב", "אלא", "אחת"]) ∧
    (liableTwo y true = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 54).take 3 = ["ההוא", "לאחר", "כפרה"]) ∧
    (newOffering a true = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoOlivesOfFatAndSeparateAwareness
