import VerifiedTalmud.Catalog
/-! 40b:3–26. First keep relative of a co-wife distinct from co-wife of a relative. Test the two attempted inferences. The great-grandmother omission bears against a decree only if omission is ruled out, which remains difficult. The deceased husband accounts for the grandfather. Ameimar can reparse the grandson through the grandfather, distinguishing paternal and maternal brothers. With the four kinship paths fixed, both grandfathers have an alternative explanation through the deceased. The son’s son closes that route for Ameimar alone. The daughter’s son closes it on either reading. Thus explaining all four requires the decree even if the earlier list is ambiguous. -/
namespace Talmud.IndirectProofsForSecondaryRelations
open Catalog

def paragraph3 : List String := ["מותר", "אדם", "בקרובת", "צרת", "חלוצתו", "ואסור", "בצרת", "קרובת", "חלוצתו:"]
def paragraph4 : List String := ["גמ׳", "איבעיא", "להו", "גזרו", "שניות", "בחלוצה", "או", "לא"]
def paragraph5 : List String := ["בערוה", "דאורייתא", "גזרו", "בהו", "רבנן", "שניות", "בחלוצה", "לא", "גזרו", "רבנן", "שניות", "או", "דלמא", "לא", "שנא"]
def paragraph6 : List String := ["ת\"ש", "הוא", "אסור", "באמה", "ובאם", "אמה", "ואילו", "אם", "אם", "אמה", "לא", "קתני"]
def paragraph7 : List String := ["דלמא", "היינו", "טעמא", "דלא", "תני", "משום", "דקבעי", "למיתני", "סיפא", "והאחין", "מותרין", "ואי", "תנא", "אם", "אם", "אמה", "ה\"א", "האחין", "מותרין", "דוקא", "באם", "אם", "אמה", "אבל", "באם", "אמה", "ובאמה", "לא"]
def paragraph8 : List String := ["וליתני", "אם", "אם", "אמה", "וליתני", "האחין", "מותרין", "בכולן", "קשיא"]
def paragraph9 : List String := ["ת\"ש", "היא", "אסורה", "באביו", "ובאבי", "אביו", "קתני", "מיהא", "אבי", "אביו", "מאי", "לאו", "משום", "חולץ", "דהויא", "לה", "כלת", "בנו"]
def paragraph10 : List String := ["לא", "משום", "מיתנא", "דהויא", "לה", "כלת", "בנו"]
def paragraph11 : List String := ["ת\"ש", "ובבן", "בנו", "מאי", "לאו", "משום", "חולץ", "דהויא", "לה", "(משום)", "אשת", "אבי", "אביו"]
def paragraph12 : List String := ["לא", "משום", "מיתנא", "והויא", "לה", "אשת", "אחי", "אבי", "אביו"]
def paragraph13 : List String := ["הא", "אמימר", "מכשר", "באשת", "אחי", "אבי", "אביו"]
def paragraph14 : List String := ["אמימר", "מוקי", "לה", "בבר", "ברא", "דסבא"]
def paragraph15 : List String := ["אי", "הכי", "היינו", "אחיו", "ובן", "אחיו", "תנא", "אחיו", "מן", "האב", "וקתני", "אחיו", "מן", "האם"]
def paragraph16 : List String := ["ת\"ש", "דתני", "ר'", "חייא", "ארבע", "מדברי", "תורה", "וארבע", "מדברי", "סופרים", "אב", "ובנו", "אחיו", "ובן", "אחיו", "מדברי", "תורה", "אבי", "אביו", "ואבי", "אמו", "בן", "בנו", "ובן", "בתו", "מד\"ס"]
def paragraph17 : List String := ["קתני", "מיהא", "אבי", "אביו", "מאי", "לאו", "משום", "חולץ", "והויא", "לה", "כלת", "בנו"]
def paragraph18 : List String := ["לא", "משום", "מיתנא", "דהויא", "לה", "כלת", "בנו"]
def paragraph19 : List String := ["ת\"ש", "אבי", "אמו", "מאי", "לאו", "משום", "חולץ", "דהויא", "לה", "כלת", "בתו"]
def paragraph20 : List String := ["לא", "משום", "מיתנא", "דהויא", "לה", "כלת", "בתו"]
def paragraph21 : List String := ["ת\"ש", "ובן", "בנו", "מאי", "לאו", "משום", "חולץ", "דהויא", "לה", "אשת", "אבי", "אביו"]
def paragraph22 : List String := ["לא", "משום", "מיתנא", "דהויא", "לה", "אשת", "אחי", "אבי", "אביו"]
def paragraph23 : List String := ["והא", "אמימר", "מכשיר", "באשת", "אחי", "אבי", "אביו", "אמימר", "מוקים", "לה", "משום", "חולץ", "וקסבר", "גזרו", "שניות", "בחלוצה"]
def paragraph24 : List String := ["ת\"ש", "ובבן", "בתו", "מאי", "לאו", "משום", "חולץ", "דהויא", "לה", "אשת", "אבי", "אמו"]
def paragraph25 : List String := ["לא", "משום", "מיתנא", "דהויא", "לה", "אשת", "אחי", "אבי", "אמו", "והא", "גבי", "שניות", "דערוה", "לא", "גזרו"]
def paragraph26 : List String := ["אלא", "לאו", "משום", "חולץ", "ושמע", "מינה", "גזרו", "שניות", "בחלוצה", "שמע", "מינה:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24 ++ paragraph25 ++ paragraph26
inductive Relative where
  | fathersFather | mothersFather | sonsSon | daughtersSon
  deriving DecidableEq
def former (ameimar : Bool) : Relative → Bool
  | .fathersFather | .mothersFather => true
  | .sonsSon => !ameimar
  | .daughtersSon => false
def explained (decree ameimar : Bool) (r : Relative) := decree || former ameimar r
def completeList (decree ameimar : Bool) :=
  explained decree ameimar .fathersFather && explained decree ameimar .mothersFather &&
  explained decree ameimar .sonsSon && explained decree ameimar .daughtersSon
def shortListFits (decree ameimar reparse omissionPossible : Bool) :=
  (!decree || omissionPossible) && explained decree ameimar .fathersFather &&
  (reparse || explained decree ameimar .sonsSon)
def allowedPath (relativeOfRival : Bool) := relativeOfRival

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 129).take 1 = ["אמימר"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 157).take 2 = ["ר'", "חייא"]) else
  false

theorem textualCase (a r o : Bool) :
    (inPassage «amemar» = true ∧
     (words.drop 0).take 9 = ["מותר", "אדם", "בקרובת", "צרת", "חלוצתו", "ואסור", "בצרת", "קרובת", "חלוצתו:"] ∧
     (words.drop 12).take 5 = ["גזרו", "שניות", "בחלוצה", "או", "לא"] ∧
     (words.drop 17).take 6 = ["בערוה", "דאורייתא", "גזרו", "בהו", "רבנן", "שניות"] ∧
     (words.drop 38).take 6 = ["ואילו", "אם", "אם", "אמה", "לא", "קתני"] ∧
     (words.drop 50).take 5 = ["דקבעי", "למיתני", "סיפא", "והאחין", "מותרין"] ∧
     (words.drop 76).take 5 = ["וליתני", "האחין", "מותרין", "בכולן", "קשיא"] ∧
     (words.drop 87).take 4 = ["קתני", "מיהא", "אבי", "אביו"] ∧
     (words.drop 99).take 7 = ["לא", "משום", "מיתנא", "דהויא", "לה", "כלת", "בנו"] ∧
     (words.drop 106).take 3 = ["ת\"ש", "ובבן", "בנו"] ∧
     (words.drop 119).take 9 = ["לא", "משום", "מיתנא", "והויא", "לה", "אשת", "אחי", "אבי", "אביו"] ∧
     (words.drop 128).take 3 = ["הא", "אמימר", "מכשר"] ∧
     (words.drop 135).take 6 = ["אמימר", "מוקי", "לה", "בבר", "ברא", "דסבא"] ∧
     (words.drop 147).take 8 = ["תנא", "אחיו", "מן", "האב", "וקתני", "אחיו", "מן", "האם"]) ∧
    (allowedPath true ≠ allowedPath false ∧ (shortListFits true a r o = o) ∧ (shortListFits false a r o = false ↔ a = true ∧ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> cases o <;> decide

theorem consequence (d a : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 156).take 9 = ["דתני", "ר'", "חייא", "ארבע", "מדברי", "תורה", "וארבע", "מדברי", "סופרים"] ∧
     (words.drop 172).take 9 = ["אבי", "אביו", "ואבי", "אמו", "בן", "בנו", "ובן", "בתו", "מד\"ס"] ∧
     (words.drop 181).take 12 = ["קתני", "מיהא", "אבי", "אביו", "מאי", "לאו", "משום", "חולץ", "והויא", "לה", "כלת", "בנו"] ∧
     (words.drop 193).take 7 = ["לא", "משום", "מיתנא", "דהויא", "לה", "כלת", "בנו"] ∧
     (words.drop 200).take 3 = ["ת\"ש", "אבי", "אמו"] ∧
     (words.drop 211).take 7 = ["לא", "משום", "מיתנא", "דהויא", "לה", "כלת", "בתו"] ∧
     (words.drop 218).take 3 = ["ת\"ש", "ובן", "בנו"] ∧
     (words.drop 230).take 9 = ["לא", "משום", "מיתנא", "דהויא", "לה", "אשת", "אחי", "אבי", "אביו"] ∧
     (words.drop 246).take 9 = ["אמימר", "מוקים", "לה", "משום", "חולץ", "וקסבר", "גזרו", "שניות", "בחלוצה"] ∧
     (words.drop 255).take 3 = ["ת\"ש", "ובבן", "בתו"] ∧
     (words.drop 267).take 15 = ["לא", "משום", "מיתנא", "דהויא", "לה", "אשת", "אחי", "אבי", "אמו", "והא", "גבי", "שניות", "דערוה", "לא", "גזרו"] ∧
     (words.drop 282).take 11 = ["אלא", "לאו", "משום", "חולץ", "ושמע", "מינה", "גזרו", "שניות", "בחלוצה", "שמע", "מינה:"]) ∧
    ((completeList d a = true ↔ d = true) ∧ (explained false a .sonsSon = false ↔ a = true) ∧ explained false a .daughtersSon = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

end Talmud.IndirectProofsForSecondaryRelations
