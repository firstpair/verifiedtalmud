import VerifiedTalmud.Catalog
/-! 37b:1–4. Code ox, donkey and camel by distinct labels. Record which end triples have three distinct species. The shared ox can be grouped at either end. The computation identifies the alternatives without settling the dilemma. Use seven for Shabbat and one and two for the two following days. The left triple repeats, while the right triple supports the broader pattern. -/
namespace Talmud.OverlappingTriplesOfOxen
open Catalog

def paragraph1 : List String := ["שור", "שור", "ושור", "חמור", "וגמל", "מהו"]
def paragraph2 : List String := ["האי", "שור", "בתרא", "בתר", "שוורים", "שדינן", "ליה", "ואכתי", "לשוורים", "הוא", "דאייעד", "למידי", "אחרינא", "לא", "אייעד", "או", "דילמא", "האי", "שור", "בתרא", "בתר", "חמור", "וגמל", "שדינן", "ליה", "ואייעד", "ליה", "לכולהו", "מיני"]
def paragraph3 : List String := ["חמור", "וגמל", "שור", "שור", "ושור", "מהו", "האי", "שור", "קמא", "בתר", "חמור", "וגמל", "שדינן", "ליה", "ואייעד", "ליה", "לכולהו", "מיני", "או", "דילמא", "בתר", "שוורים", "שדינן", "ליה", "ואכתי", "לשוורים", "הוא", "דאייעד", "למינא", "אחרינא", "לא", "אייעד"]
def paragraph4 : List String := ["שבת", "שבת", "ושבת", "אחד", "בשבת", "ושני", "בשבת", "מהו", "הא", "שבת", "בתרייתא", "בתר", "שבת", "הוא", "דשדינן", "ליה", "ואכתי", "לשבת", "הוא", "דאייעד", "לימות", "החול", "לא", "אייעד", "או", "דילמא", "בתר", "אחד", "בשבת", "ושני", "בשבת", "שדינן", "ליה", "ואייעד", "ליה", "לכולי", "יומא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
def context37ap27 : List String := ["איבעיא", "להו", "נגח"]
def varied (a b c : Nat) := a != b && b != c && a != c
def patterns (a b c d e : Nat) := (varied a b c, varied c d e)

theorem textualCase (a b c : Nat) :
    ((words.drop 0).take 5 = ["שור", "שור", "ושור", "חמור", "וגמל"] ∧
     (words.drop 6).take 5 = ["האי", "שור", "בתרא", "בתר", "שוורים"] ∧
     (words.drop 41).take 6 = ["האי", "שור", "קמא", "בתר", "חמור", "וגמל"]) ∧
    (((context37ap27.drop 0).take 3 = ["איבעיא", "להו", "נגח"]) ∧ (a ≠ b → b ≠ c → a ≠ c → patterns a a a b c = (false, true) ∧ patterns b c a a a = (true, false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro ab bc ac
  simp [patterns, varied, ab, bc, ac, Ne.symm ab, Ne.symm ac]

theorem consequence  :
    ((words.drop 67).take 7 = ["שבת", "שבת", "ושבת", "אחד", "בשבת", "ושני", "בשבת"] ∧
     (words.drop 100).take 4 = ["ואייעד", "ליה", "לכולי", "יומא"]) ∧
    (patterns 7 7 7 1 2 = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OverlappingTriplesOfOxen
