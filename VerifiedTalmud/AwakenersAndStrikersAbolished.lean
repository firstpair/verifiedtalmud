import VerifiedTalmud.Catalog
/-! 48a:7–8. The Levites daily said “Awake, why do You sleep, O Lord?”, implying God sleeps. The first flag says the practice existed, the second that it misled. Yoḥanan the High Priest, who abolished it, is named in the mishna, not in this paragraph. They cut the calf between its horns so that blood fell into its eyes; it looked like a blemish, so he abolished it. -/
namespace Talmud.AwakenersAndStrikersAbolished
open Catalog

def paragraph7 : List String := ["ואף", "הוא", "ביטל", "את", "המעוררים", "מאי", "מעוררים", "אמר", "רחבה", "בכל", "יום", "ויום", "שהיו", "עומדים", "לוים", "על", "דוכן", "ואומרים", "(תהלים", "מד,", "כד)", "עורה", "למה", "תישן", "ה'", "אמר", "להן", "וכי", "יש", "שינה", "לפני", "המקום", "והלא", "כבר", "נאמר", "(תהלים", "קכא,", "ד)", "הנה", "לא", "ינום", "ולא", "יישן", "שומר", "ישראל", "אלא", "בזמן", "שישראל", "שרויין", "בצער", "ועובדי", "כוכבים", "בנחת", "ושלוה", "לכך", "נאמר", "עורה", "למה", "תישן", "ה'"]
def paragraph8 : List String := ["ואת", "הנוקפים", "מאי", "נוקפים", "אמר", "רב", "יהודה", "אמר", "שמואל", "שהיו", "מסרטין", "לעגל", "בין", "קרניו", "כדי", "שיפול", "דם", "בעיניו", "אתא", "איהו", "בטיל", "משום", "דמיחזי", "כי", "מומא"]

def words : List String := paragraph7 ++ paragraph8
abbrev abolished (practiced misleading : Bool) : Bool := practiced && misleading

def inPassage (p : Person) : Bool :=
  if p = «rahava» then decide ((words.drop 7).take 2 = ["אמר", "רחבה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 64).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 66).take 3 = ["יהודה", "אמר", "שמואל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rahava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 25).take 7 = ["אמר", "להן", "וכי", "יש", "שינה", "לפני", "המקום"]) ∧
    (abolished true true = true ∧ abolished p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (m : Bool) :
    (inPassage «rahava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 78).take 7 = ["אתא", "איהו", "בטיל", "משום", "דמיחזי", "כי", "מומא"]) ∧
    (abolished true true = true ∧ abolished false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AwakenersAndStrikersAbolished
