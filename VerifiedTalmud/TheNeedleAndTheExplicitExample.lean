import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 31a:10–11. In the exchange with Rav Menashe take the knife as the explicit example. Compare a broad reading extending to the needle with a gloss limited to the example. Both accept the named case and diverge only on the extra case. The final reply entertains a separate preventive concern involving the two shapes. Under a general permission, stating the exception to that concern matters exactly if the concern was live. The inference from apparent redundancy therefore need not settle the needle question. -/
namespace Talmud.TheNeedleAndTheExplicitExample
open Catalog

def paragraph10 : List String := ["מחטא", "דאושכפי", "מאי", "אמר", "ליה", "תנינא", "אפילו", "כל", "שהוא", "מאי", "לאו", "מחטא", "דאושכפי", "לא", "איזמל", "איזמל", "בהדיא", "קתני", "לה", "פרושי", "קא", "מפרש", "מאי", "כל", "שהו", "איזמל"]
def paragraph11 : List String := ["ה\"נ", "מסתברא", "דאי", "ס\"ד", "מחטא", "דאושכפי", "השתא", "מחטא", "דאושכפי", "שריא", "איזמל", "מיבעיא", "איזמל", "אצטריכא", "ליה", "ס\"ד", "אמינא", "ליגזר", "איזמל", "שאין", "לו", "קרנים", "אטו", "איזמל", "שיש", "לו", "קרנים", "קא", "משמע", "לן:"]
def context31ap9 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרב", "אויא", "לרב", "מנשה", "מחטא", "מאי", "אמר", "ליה", "מחטא", "מבזע", "בזע"]
def context31ap8 : List String := ["בד\"א", "בזמן", "שהוליך", "ולא", "הביא", "וכו':", "אמר", "רב", "מנשה", "באיזמל", "שאין", "לו", "קרנים"]
def words : List String := paragraph10 ++ paragraph11

def permission (general guarded specialReason : Bool) := general && (!guarded || specialReason)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-avya» then decide ((context31ap9.drop 2).take 5 = ["רב", "אחא", "בריה", "דרב", "אויא"]) else
  if p = «rav-menashe» then decide ((context31ap8.drop 7).take 2 = ["רב", "מנשה"]) else
  false

theorem gloss (needle : Bool) :
    (inPassage «rav-aha-b-rav-avya» = true ∧
     inPassage «rav-menashe» = true ∧
     (words.drop 19).take 7 = ["פרושי", "קא", "מפרש", "מאי", "כל", "שהו", "איזמל"]) ∧
    ((permission true needle true ≠ permission true needle false ↔ needle = true) ∧ permission true false false = true) := by
  refine ⟨by decide, ?_⟩
  cases needle <;> decide

theorem redundancy (concern : Bool) :
    (inPassage «rav-aha-b-rav-avya» = true ∧
     inPassage «rav-menashe» = true ∧
     (context31ap8.drop 9).take 4 = ["באיזמל", "שאין", "לו", "קרנים"] ∧
     (words.drop 43).take 10 = ["ליגזר", "איזמל", "שאין", "לו", "קרנים", "אטו", "איזמל", "שיש", "לו", "קרנים"]) ∧
    ((permission true concern true ≠ permission true concern false ↔ concern = true) ∧ permission false concern true = false) := by
  refine ⟨by decide, ?_⟩
  cases concern <;> decide

end Talmud.TheNeedleAndTheExplicitExample
