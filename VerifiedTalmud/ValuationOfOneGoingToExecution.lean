import VerifiedTalmud.Catalog
/-! 37b:9–11. The first flag marks a man condemned to death, the second that the ruling follows Rabbi Ḥananya ben Akavya. On the baraita’s view the condemned man has said nothing. He is valuated, since the valuation is a fixed sum: on this view the vow binds whether or not he is condemned. -/
namespace Talmud.ValuationOfOneGoingToExecution
open Catalog

def paragraph9 : List String := ["(ויקרא", "כז,", "כט)", "כל", "חרם", "אשר", "יחרם", "מן", "האדם", "לא", "יפדה", "למה", "לי", "מיבעי", "ליה", "לכדתניא", "מנין", "ליוצא", "ליהרג", "ואמר", "אחד", "ערכו", "עלי", "מנין", "שלא", "אמר", "כלום"]
def paragraph10 : List String := ["שנאמר", "כל", "חרם", "אשר", "יחרם", "מן", "האדם", "לא", "יפדה", "יכול", "אף", "קודם", "שנגמר", "דינו", "כן", "ת\"ל", "מן", "האדם", "ולא", "כל", "האדם"]
def paragraph11 : List String := ["ולרבי", "חנניא", "בן", "עקביא", "דאמר", "נערך", "מפני", "שדמיו", "קצובין", "האי", "כל", "חרם", "מאי", "עביד", "ליה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev vowBinding (condemned akavyaView : Bool) : Bool := !condemned || akavyaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hananyah-b-akabia» then decide ((words.drop 49).take 3 = ["חנניא", "בן", "עקביא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-hananyah-b-akabia» = true ∧
     (words.drop 23).take 4 = ["מנין", "שלא", "אמר", "כלום"]) ∧
    (vowBinding c false = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-hananyah-b-akabia» = true ∧
     (words.drop 53).take 4 = ["נערך", "מפני", "שדמיו", "קצובין"]) ∧
    (vowBinding c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ValuationOfOneGoingToExecution
