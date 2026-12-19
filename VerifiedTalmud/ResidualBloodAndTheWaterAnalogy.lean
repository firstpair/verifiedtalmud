import VerifiedTalmud.Catalog
/-! 16b:2. Rav Shmuel bar Ami points to residual blood, poured out like water. Rabbi Zeira sets it aside. Compare the simple pouring test with one also requiring the classification stated in the next verse reading. For the residual blood outside the life-blood class the reply rules out even preparation of ordinary food for impurity. Any further restriction for consecrated food therefore leaves the answer unchanged. -/
namespace Talmud.ResidualBloodAndTheWaterAnalogy
open Catalog

def words : List String := ["אמר", "ליה", "ר'", "זירא", "הנח", "לדם", "התמצית", "דאפי'", "בחולין", "נמי", "לא", "מכשיר"]

def context16bp2 : List String := ["אמר", "ליה", "ר'", "זירא", "הנח", "לדם", "התמצית", "דאפי'", "בחולין", "נמי", "לא", "מכשיר"]
def context16bp1 : List String := ["דם", "שאינו", "נשפך", "כמים", "אינו", "מכשיר", "מתקיף", "לה", "רב", "שמואל", "בר", "אמי", "הרי", "דם", "התמצית", "דנשפך", "כמים", "ואינו", "מכשיר"]
def context16bp3 : List String := ["קבלה", "מיניה", "רב", "שמואל", "בר", "אמי", "דאמר", "רחמנא", "(דברים", "יב,", "כג)", "רק", "חזק", "לבלתי", "אכול", "הדם", "כי", "הדם", "הוא", "הנפש", "דם", "שהנפש", "יוצאה", "בו", "קרוי", "דם", "דם", "שאין", "הנפש", "יוצאה", "בו", "אינו", "קרוי", "דם"]
def qualifies (poured lifeBlood : Bool) := poured && lifeBlood
def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context16bp2.drop 2).take 2 = ["ר'", "זירא"]) else
  if p = «rebbi-samuel-b-immi» then decide ((context16bp1.drop 8).take 4 = ["רב", "שמואל", "בר", "אמי"]) else
  false

theorem textualCase (p l : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rebbi-samuel-b-immi» = true ∧
     (words.drop 4).take 3 = ["הנח", "לדם", "התמצית"]) ∧
    (((context16bp1.drop 12).take 7 = ["הרי", "דם", "התמצית", "דנשפך", "כמים", "ואינו", "מכשיר"] ∧ (context16bp3.drop 26).take 8 = ["דם", "שאין", "הנפש", "יוצאה", "בו", "אינו", "קרוי", "דם"]) ∧ (p ≠ qualifies p l ↔ p = true ∧ l = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

theorem consequence (p allowed : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 7).take 5 = ["דאפי'", "בחולין", "נמי", "לא", "מכשיר"]) ∧
    (((context16bp3.drop 26).take 8 = ["דם", "שאין", "הנפש", "יוצאה", "בו", "אינו", "קרוי", "דם"]) ∧ (qualifies p false = false ∧ (qualifies p false && allowed) = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases allowed <;> decide

end Talmud.ResidualBloodAndTheWaterAnalogy
