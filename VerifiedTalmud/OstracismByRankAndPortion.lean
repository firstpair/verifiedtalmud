import VerifiedTalmud.Catalog
/-! 16a:16–18. Ranks are numbers: teacher above student, own city above another city, the Nasi above all Israel. A ban issued at a rank binds every lower rank but not a higher one. רשב"ג in this baraita is taken to be Rabban Shimon ben Gamliel II. Each issuer annuls only his own portion, so a ban by k judges is lifted only when all k have annulled their own portions; three others cannot lift it. -/
namespace Talmud.OstracismByRankAndPortion
open Catalog

def paragraph16 : List String := ["דאיבעיא", "להו", "הני", "בי", "תלתא", "דשמיתו", "מהו", "למיתי", "תלתא", "אחריני", "ושרו", "ליה", "ת\"ש", "מנודה", "לרב", "מנודה", "לתלמיד", "מנודה", "לתלמיד", "אינו", "מנודה", "לרב"]
def paragraph17 : List String := ["מנודה", "לעירו", "מנודה", "לעיר", "אחרת", "מנודה", "לעיר", "אחרת", "אינו", "מנודה", "לעירו", "מנודה", "לנשיא", "מנודה", "לכל", "ישראל", "מנודה", "לכל", "ישראל", "אינו", "מנודה", "לנשיא", "רשב\"ג", "אומר", "אחד", "מן", "התלמידים", "שנידה", "ומת", "חלקו", "אינו", "מופר"]
def paragraph18 : List String := ["ש\"מ", "תלת", "שמע", "מינה", "תלמיד", "שנידה", "לכבודו", "נידויו", "נידוי", "ושמע", "מינה", "כל", "אחד", "ואחד", "מיפר", "חלקו", "וש\"מ", "הני", "בי", "תלתא", "דשמיתו", "לא", "אתו", "תלתא", "אחריני", "ושרו", "ליה"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev binds (issuer subject : Nat) : Prop := subject ≤ issuer
abbrev lifted (issuers ownAnnulled : Nat) : Prop := ownAnnulled = issuers

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 44).take 2 = ["רשב\"ג", "אומר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 33).take 11 = ["מנודה", "לנשיא", "מנודה", "לכל", "ישראל", "מנודה", "לכל", "ישראל", "אינו", "מנודה", "לנשיא"]) ∧
    (binds (n + 1) n ∧ ¬ binds n (n + 1)) := by
  refine ⟨by decide, ?_⟩
  unfold binds
  omega

theorem consequence (k : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 65).take 5 = ["כל", "אחד", "ואחד", "מיפר", "חלקו"]) ∧
    (lifted k k ∧ ¬ lifted (k + 1) k) := by
  refine ⟨by decide, ?_⟩
  unfold lifted
  omega

end Talmud.OstracismByRankAndPortion
