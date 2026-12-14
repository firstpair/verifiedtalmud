import VerifiedTalmud.Catalog
/-! 20a:3–4. The flags mark blood poured out like water and blood of offerings. Rabbi Ḥiyya bar Abba, citing Rabbi Yoḥanan, reads “pour it out like water”: only such blood enables, so the blood of offerings does not. The flags mark slaughterhouse liquids and ordinary liquids. Rabbi Yosei son of Rabbi Ḥanina: they are pure and do not enable. -/
namespace Talmud.SacredBloodAndSlaughterhouseLiquids
open Catalog

def paragraph3 : List String := ["אי", "נימא", "דאיתכשר", "בדם", "והא", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "מנין", "לדם", "קדשים", "שאינו", "מכשיר", "שנאמר", "(דברים", "יב,", "כד)", "לא", "תאכלנו", "על", "הארץ", "תשפכנו", "כמים", "דם", "שנשפך", "כמים", "מכשיר", "ושאינו", "נשפך", "כמים", "אינו", "מכשיר"]
def paragraph4 : List String := ["ואלא", "דאיתכשר", "במשקי", "בית", "מטבחיא", "והא", "א\"ר", "יוסי", "בר'", "חנינא", "משקי", "בית", "מטבחיא", "לא", "דיין", "שהן", "דכן", "אלא", "שאין", "מכשירין"]

def words : List String := paragraph3 ++ paragraph4
abbrev enables (pouredLikeWater sacred : Bool) := pouredLikeWater && !sacred
abbrev slaughterhouseEnables (slaughterhouseLiquid ordinary : Bool) := !slaughterhouseLiquid && ordinary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 6).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["יוחנן", "מנין"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 42).take 1 = ["יוסי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 26).take 4 = ["דם", "שנשפך", "כמים", "מכשיר"]) ∧
    (enables true false = true ∧ enables p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 45).take 10 = ["משקי", "בית", "מטבחיא", "לא", "דיין", "שהן", "דכן", "אלא", "שאין", "מכשירין"]) ∧
    (slaughterhouseEnables true o = false ∧ slaughterhouseEnables false true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SacredBloodAndSlaughterhouseLiquids
