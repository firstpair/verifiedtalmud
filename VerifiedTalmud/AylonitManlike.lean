import VerifiedTalmud.Catalog
/-! 11a:1–2. Manlike, barren. Two hundred. -/
namespace Talmud.AylonitManlike
open Catalog

def paragraph1 : List String := ["אף", "אנו", "נאמר", "איילונית", "דוכרנית", "דלא", "ילדה:"]
def paragraph2 : List String := ["מתני׳", "הגיורת", "והשבויה", "והשפחה", "שנפדו", "ושנתגיירו", "ושנשתחררו", "פחותות", "מבנות", "שלש", "שנים", "ויום", "אחד", "כתובתן", "מאתים", "ויש", "להן", "טענת", "בתולין:"]

def words : List String := paragraph1 ++ paragraph2
abbrev ketuba4361 : Nat := 200

theorem textualCase  :
    ((words.drop 0).take 7 = ["אף", "אנו", "נאמר", "איילונית", "דוכרנית", "דלא", "ילדה:"]) ∧
    (ketuba4361 = 200) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 8 = ["פחותות", "מבנות", "שלש", "שנים", "ויום", "אחד", "כתובתן", "מאתים"]) ∧
    (ketuba4361 = 200) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AylonitManlike
