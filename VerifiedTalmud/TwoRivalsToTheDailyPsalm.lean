import VerifiedTalmud.Catalog
/-! 4b:18–19. Record the two features invoked in the comparison, alphabetic order and universal provision. Psalm 119 offers eight lines per letter. Psalm 136 also celebrates food for all. Only the joint test selects a single candidate among the three as characterized here. -/
namespace Talmud.TwoRivalsToTheDailyPsalm
open Catalog

def paragraph18 : List String := ["אילימא", "משום", "דאתיא", "באל\"ף", "בי\"ת", "נימא", "(תהלים", "קיט,", "א)", "אשרי", "תמימי", "דרך", "דאתיא", "בתמניא", "אפין"]
def paragraph19 : List String := ["אלא", "משום", "דאית", "ביה", "(תהלים", "קמה,", "טז)", "פותח", "את", "ידך", "נימא", "הלל", "הגדול", "דכתיב", "ביה", "(תהלים", "קלו,", "כה)", "נותן", "לחם", "לכל", "בשר"]

def words : List String := paragraph18 ++ paragraph19
abbrev candidates115 := [(145, true, true), (119, true, false), (136, false, true)]
abbrev psalms115 (a f : Bool) := (candidates115.filter fun p => (!a || p.2.1) && (!f || p.2.2)).map Prod.fst

theorem textualCase  :
    ((words.drop 0).take 5 = ["אילימא", "משום", "דאתיא", "באל\"ף", "בי\"ת"] ∧
     (words.drop 9).take 6 = ["אשרי", "תמימי", "דרך", "דאתיא", "בתמניא", "אפין"]) ∧
    (psalms115 true false = [145,119]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 3 = ["פותח", "את", "ידך"] ∧
     (words.drop 25).take 3 = ["נימא", "הלל", "הגדול"] ∧
     (words.drop 33).take 4 = ["נותן", "לחם", "לכל", "בשר"]) ∧
    (psalms115 false true = [145,136] ∧ psalms115 true true = [145]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoRivalsToTheDailyPsalm
