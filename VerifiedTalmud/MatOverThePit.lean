import VerifiedTalmud.Catalog
/-! 68a:3–4. The verse “Turn to your right or to your left” told him to turn aside from the covered pit. The first flag marks a pit ahead, the second turning aside. The sage is Rav Sheshet by the context of the story; his name is not in the cited paragraphs, so only Rav Ḥisda is listed. He answers Rav Ḥisda with three signs: Rav Ḥisda’s snort, the child’s verse, and the servants’ reputation. -/
namespace Talmud.MatOverThePit
open Catalog

def paragraph3 : List String := ["כי", "קא", "נפיק", "כרו", "ליה", "בירא", "ושדו", "ליה", "ציפתא", "עילויה", "ואמרי", "ליה", "ליתי", "מר", "לינח", "נחר", "ליה", "רב", "חסדא", "מאחוריה", "אמר", "ליה", "לינוקא", "פסוק", "לי", "פסוקיך", "אמר", "ליה", "(שמואל", "ב", "ב,", "כא)", "נטה", "לך", "על", "ימינך", "או", "על", "שמאלך", "אמר", "ליה", "לשמעיה", "מאי", "קא", "חזית", "אמר", "ליה", "ציפיתא", "דשדיא", "אמר", "ליה", "הדר", "מינה"]
def paragraph4 : List String := ["לבתר", "דנפק", "אמר", "ליה", "רב", "חסדא", "מנא", "הוה", "ידע", "מר", "אמר", "ליה", "חדא", "דנחר", "לי", "מר", "ועוד", "דפסק", "לי", "ינוקא", "פסוקא", "ועוד", "דחשידי", "עבדי", "דלא", "מעלו"]

def words : List String := paragraph3 ++ paragraph4
abbrev avoids (pitAhead turnAside : Bool) := !pitAhead || turnAside
abbrev signs (snort verse servants : Nat) : Nat := snort + verse + servants

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 15).take 4 = ["נחר", "ליה", "רב", "חסדא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 32).take 7 = ["נטה", "לך", "על", "ימינך", "או", "על", "שמאלך"]) ∧
    (avoids true t = t ∧ avoids false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 74).take 5 = ["ועוד", "דחשידי", "עבדי", "דלא", "מעלו"]) ∧
    (signs 1 1 1 = 3 ∧ signs a b c = c + b + a) := by
  refine ⟨by decide, ?_⟩
  unfold signs
  omega

end Talmud.MatOverThePit
