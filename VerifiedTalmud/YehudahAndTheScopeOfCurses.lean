import VerifiedTalmud.Catalog
/-! 15b:25. Yehuda’s reason is the noun for curses. The question contrasts it with the writing verb. The noun occurs twice in the answer. Filtering the two candidates keeps the curses and excludes commands from the scroll. -/
namespace Talmud.YehudahAndTheScopeOfCurses
open Catalog

def words : List String := ["אטו", "טעמיה", "דר'", "יהודה", "משום", "דכתיב", "וכתב", "טעמיה", "דר'", "יהודה", "משום", "דכתיב", "אלות", "אלות", "אין", "צואות", "לא"]

inductive TextKind where | curse | command deriving DecidableEq
abbrev copyToScroll (t : TextKind) := decide (t = .curse)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["דר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 7 = ["אטו", "טעמיה", "דר'", "יהודה", "משום", "דכתיב", "וכתב"] ∧
     (words.drop 10).take 3 = ["משום", "דכתיב", "אלות"]) ∧
    (words.count "אלות" = 2 ∧ words.count "וכתב" = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 4 = ["אלות", "אין", "צואות", "לא"]) ∧
    ([TextKind.curse,.command].filter copyToScroll = [.curse]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudahAndTheScopeOfCurses
