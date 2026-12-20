import VerifiedTalmud.Catalog
/-! 29b:15. Apply the contrast between Rabbi Yehuda and Rabbi Shimon as a test of scope. The butcher is suspected of substituting forbidden fat. A blanket restriction and an offense-linked one agree for implicated goods and separate only for unrelated ones. Rav Pappa challenges Rava’s extension to nuts. Rava treats them as a means to induce children to supply the prohibited fat. That makes the additional restriction compatible with Rabbi Shimon’s narrower rationale without adopting Rabbi Yehuda’s blanket rule. -/
namespace Talmud.TheButcherAndTheNuts
open Catalog

def words : List String := ["ההוא", "טבחא", "דהוה", "חשוד", "לזבוני"]
def context29bp13 : List String := ["מתני׳", "החשוד", "להיות", "מוכר", "תרומה", "לשום", "חולין", "אין", "לוקחין", "ממנו", "אפילו", "מים", "ומלח", "דברי", "רבי", "יהודה", "רבי", "שמעון", "אומר", "כל", "שיש", "בו", "זיקת", "תרומה", "ומעשרות", "אין", "לוקחין", "ממנו:"]
def context30ap1 : List String := ["תרבא", "דאטמא", "במר", "דכנתא", "קנסיה", "רבא", "לזבוני", "אפי'", "אמגוזי", "אמר", "ליה", "רב", "פפא", "לרבא", "כמאן", "כרבי", "יהודה", "אי", "כרבי", "יהודה", "אפי'", "מים", "ומלח", "נמי"]
def context30ap2 : List String := ["לעולם", "ר'", "שמעון", "ובאיסורא", "דגופיה", "קנסינן", "ליה", "סתם", "דרדקי", "גרו", "באמגוזי", "ואזיל", "ומשבש", "לבני", "טבחי", "וגרי", "להו", "באמגוזי", "ומייתו", "ליה", "תרבא", "דאטמא", "ומזבין", "ליה", "במר", "דכנתא:"]


def blockSale (blanket implicated : Bool) := blanket || implicated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context29bp13.drop 13).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((context29bp13.drop 16).take 2 = ["רבי", "שמעון"]) else
  if p = «rava» then decide ((context30ap1.drop 4).take 2 = ["קנסיה", "רבא"]) else
  if p = «rav-pappa» then decide ((context30ap1.drop 11).take 2 = ["רב", "פפא"]) else
  false

theorem related (linked : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context30ap1.drop 0).take 4 = ["תרבא", "דאטמא", "במר", "דכנתא"] ∧
     (context30ap2.drop 3).take 4 = ["ובאיסורא", "דגופיה", "קנסינן", "ליה"] ∧
     (words.drop 0).take 5 = ["ההוא", "טבחא", "דהוה", "חשוד", "לזבוני"]) ∧
    (blockSale true linked ≠ blockSale false linked ↔ linked = false) := by
  refine ⟨by decide, ?_⟩
  cases linked <;> decide

theorem indirect :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context30ap2.drop 7).take 4 = ["סתם", "דרדקי", "גרו", "באמגוזי"] ∧
     (words.drop 2).take 3 = ["דהוה", "חשוד", "לזבוני"]) ∧
    (blockSale false true = true ∧ blockSale false false = false ∧ blockSale true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheButcherAndTheNuts
