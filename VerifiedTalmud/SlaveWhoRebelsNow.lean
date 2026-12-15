import VerifiedTalmud.Catalog
/-! 3b:14–16. A Divine Voice: any slave who rebels now will succeed; Herod, a slave of the Hasmoneans, killed his masters. The flags mark a slave and rebellion now. He killed all the Sages who expounded “one from among your brothers” and spared Bava ben Buta to take counsel from him. -/
namespace Talmud.SlaveWhoRebelsNow
open Catalog

def paragraph14 : List String := ["הורדוס", "עבדא", "דבית", "חשמונאי", "הוה", "נתן", "עיניו", "באותה", "תינוקת", "יומא", "חד", "שמע", "ההוא", "גברא", "בת", "קלא", "דאמר", "כל", "עבדא", "דמריד", "השתא", "מצלח", "קם", "קטלינהו", "לכולהו", "מרותיה", "ושיירה", "לההיא", "ינוקתא", "כי", "חזת", "ההיא", "ינוקתא", "דקא", "בעי", "למינסבה", "סליקא", "לאיגרא", "ורמא", "קלא", "אמרה", "כל", "מאן", "דאתי", "ואמר", "מבית", "חשמונאי", "קאתינא", "עבדא", "הוא", "דלא", "אישתיירא", "מינייהו", "אלא", "ההיא", "ינוקתא", "וההיא", "ינוקתא", "נפלה", "מאיגרא", "לארעא"]
def paragraph15 : List String := ["טמנה", "שבע", "שנין", "בדובשא", "איכא", "דאמרי", "בא", "עליה", "איכא", "דאמרי", "לא", "בא", "עליה", "דאמרי", "לה", "בא", "עליה", "הא", "דטמנה", "ליתוביה", "ליצריה", "ודאמרי", "לה", "לא", "בא", "עליה", "האי", "דטמנה", "כי", "היכי", "דנאמרו", "בת", "מלך", "נסב"]
def paragraph16 : List String := ["אמר", "מאן", "דריש", "(דברים", "יז,", "טו)", "מקרב", "אחיך", "תשים", "עליך", "מלך", "רבנן", "קם", "קטלינהו", "לכולהו", "רבנן", "שבקיה", "לבבא", "בן", "בוטא", "למשקל", "עצה", "מניה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev succeeds (slave rebelsNow : Bool) : Bool := slave && rebelsNow
abbrev sparedSage (p : Person) : Bool := decide (p = «bava-b-buta»)

def inPassage (p : Person) : Bool :=
  if p = «herod» then decide ((words.drop 0).take 1 = ["הורדוס"]) else
  if p = «bava-b-buta» then decide ((words.drop 112).take 3 = ["לבבא", "בן", "בוטא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «herod» = true ∧
     inPassage «bava-b-buta» = true ∧
     (words.drop 17).take 5 = ["כל", "עבדא", "דמריד", "השתא", "מצלח"]) ∧
    (succeeds true r = r ∧ succeeds false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «herod» = true ∧
     inPassage «bava-b-buta» = true ∧
     (words.drop 111).take 7 = ["שבקיה", "לבבא", "בן", "בוטא", "למשקל", "עצה", "מניה"]) ∧
    (sparedSage «bava-b-buta» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaveWhoRebelsNow
