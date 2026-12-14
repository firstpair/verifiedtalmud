import VerifiedTalmud.Catalog
/-! 89b:9–11. The first flag selects Rabbi Elazar ben Azarya, the second that he married her. For him the addition was written only on condition that he marry her. Without a written contract she has only the fixed one hundred or two hundred; “everything” means the written sum. The number 500 is an illustrative written sum. -/
namespace Talmud.WidowFromBetrothalCollectsAll
open Catalog

def paragraph9 : List String := ["אמר", "ליה", "מר", "קשישא", "בריה", "דרב", "חסדא", "לרב", "אשי", "אלמנה", "מן", "האירוסין", "מנלן", "דאית", "לה", "כתובה", "אילימא", "מהא", "נתארמלה", "או", "נתגרשה", "בין", "מן", "האירוסין", "בין", "מן", "הנשואין", "גובה", "את", "הכל", "דלמא", "דכתב", "לה"]
def paragraph10 : List String := ["וכ\"ת", "אי", "כתב", "לה", "מאי", "למימרא", "לאפוקי", "מדרבי", "אלעזר", "בן", "עזריה", "דאמר", "שלא", "כתב", "לה", "אלא", "ע\"מ", "שהוא", "כונסה"]
def paragraph11 : List String := ["דיקא", "נמי", "דקתני", "גובה", "את", "הכל", "אי", "אמרת", "בשלמא", "דכתב", "לה", "משום", "הכי", "גובה", "את", "הכל", "אלא", "אי", "אמרת", "דלא", "כתב", "לה", "מאי", "גובה", "את", "הכל", "מנה", "מאתים", "הוא", "דאית", "לה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev collectsAddition (elazarView married : Bool) : Bool := !elazarView || married
abbrev collects (wrote : Bool) (written base : Nat) : Nat := if wrote then written else base

def inPassage (p : Person) : Bool :=
  if p = «mar-keshisha-son-of-rav-hisda» then decide ((words.drop 2).take 5 = ["מר", "קשישא", "בריה", "דרב", "חסדא"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 40).take 4 = ["מדרבי", "אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase (e m : Bool) :
    (inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 39).take 5 = ["לאפוקי", "מדרבי", "אלעזר", "בן", "עזריה"]) ∧
    (collectsAddition e m = false ↔ e = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases m <;> decide

theorem consequence  :
    (inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 78).take 5 = ["מנה", "מאתים", "הוא", "דאית", "לה"]) ∧
    (collects false 500 200 = 200 ∧ collects true 500 200 = 500 ∧ collects false 500 100 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WidowFromBetrothalCollectsAll
