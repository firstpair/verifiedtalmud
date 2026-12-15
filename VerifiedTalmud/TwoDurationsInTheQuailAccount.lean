import VerifiedTalmud.Catalog
/-! 75b:2. The reconciliation distinguishes the intermediate group from the wicked. The first assignment ends at the second group marker. Check that the delayed suffering clause ends with the same three words as the month citation. -/
namespace Talmud.TwoDurationsInTheQuailAccount
open Catalog

def words : List String := ["(במדבר", "יא,", "לג)", "הבשר", "עודנו", "בין", "שיניהם", "וכתיב", "(במדבר", "יא,", "כ)", "עד", "חדש", "ימים", "הא", "כיצד", "בינונים", "לאלתר", "מתו", "רשעים", "מצטערין", "והולכין", "עד", "חדש", "ימים"]

abbrev clause69 (w : String) := (words.drop (words.idxOf w + 1)).takeWhile (fun x => x != "רשעים")

theorem textualCase  :
    ((words.drop 3).take 4 = ["הבשר", "עודנו", "בין", "שיניהם"] ∧
     (words.drop 11).take 3 = ["עד", "חדש", "ימים"] ∧
     (words.drop 16).take 3 = ["בינונים", "לאלתר", "מתו"]) ∧
    (clause69 "בינונים" = ["לאלתר","מתו"] ∧ words.idxOf "שיניהם" < words.idxOf "בינונים") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 6 = ["רשעים", "מצטערין", "והולכין", "עד", "חדש", "ימים"]) ∧
    ((clause69 "רשעים").drop 2 = (words.drop (words.idxOf "עד")).take 3 ∧ words.count "חדש" = 2 ∧ words.count "לאלתר" = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoDurationsInTheQuailAccount
