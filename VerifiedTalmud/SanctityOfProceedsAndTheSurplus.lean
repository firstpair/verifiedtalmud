import VerifiedTalmud.Catalog
/-! 26a:1–3. Rank the items in the Mishnah by sanctity. The model tests only the prohibition on descending. Apply the same order to unspent proceeds. Strict descent is transitive across any intermediate item. -/
namespace Talmud.SanctityOfProceedsAndTheSurplus
open Catalog

def paragraph1 : List String := ["יקחו", "ספרים", "ספרים", "לוקחין", "תורה"]
def paragraph2 : List String := ["אבל", "אם", "מכרו", "תורה", "לא", "יקחו", "ספרים", "ספרים", "לא", "יקחו", "מטפחות", "מטפחות", "לא", "יקחו", "תיבה", "תיבה", "לא", "יקחו", "בית", "הכנסת", "בית", "הכנסת", "לא", "יקחו", "את", "הרחוב"]
def paragraph3 : List String := ["וכן", "במותריהן:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
inductive Item where | square | synagogue | ark | cloth | books | torah deriving DecidableEq
open Item
abbrev rank : Item → Nat | square => 0 | synagogue => 1 | ark => 2 | cloth => 3 | books => 4 | torah => 5
abbrev downgrade (sold bought : Item) (_surplus : Bool) := rank bought < rank sold

theorem textualCase  :
    ((words.drop 2).take 3 = ["ספרים", "לוקחין", "תורה"] ∧
     (words.drop 5).take 7 = ["אבל", "אם", "מכרו", "תורה", "לא", "יקחו", "ספרים"]) ∧
    (¬ downgrade books torah false ∧ downgrade torah books false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Item) :
    ((words.drop 12).take 4 = ["ספרים", "לא", "יקחו", "מטפחות"] ∧
     (words.drop 25).take 6 = ["בית", "הכנסת", "לא", "יקחו", "את", "הרחוב"] ∧
     (words.drop 31).take 2 = ["וכן", "במותריהן:"]) ∧
    (downgrade a b false → downgrade b c false → downgrade a c true) := by
  refine ⟨by decide, ?_⟩
  exact fun h k => Nat.lt_trans k h

end Talmud.SanctityOfProceedsAndTheSurplus
