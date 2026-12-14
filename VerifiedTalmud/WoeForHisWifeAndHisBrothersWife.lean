import VerifiedTalmud.Catalog
/-! 29a:5–6. Three brothers, two married to two sisters; one is single. The flag marks that he betrothed the yevama by levirate betrothal. Beit Hillel: he releases the betrothed yevama with a bill of divorce and ḥalitza, and his brother’s wife with ḥalitza: three acts. -/
namespace Talmud.WoeForHisWifeAndHisBrothersWife
open Catalog

def paragraph5 : List String := ["מתני׳", "שלשה", "אחין", "שנים", "נשואים", "שתי", "אחיות", "ואחד", "מופנה", "מת", "אחד", "מבעלי", "אחיות", "ועשה", "בה", "מופנה", "מאמר", "ואח\"כ", "מת", "אחיו", "השני"]
def paragraph6 : List String := ["בש\"א", "אשתו", "עמו", "והלזו", "תצא", "משום", "אחות", "אשה", "וב\"ה", "אומרים", "מוציא", "את", "אשתו", "בגט", "ובחליצה", "ואשת", "אחיו", "בחליצה", "זו", "היא", "שאמרו", "אוי", "לו", "על", "אשתו", "ואוי", "לו", "על", "אשת", "אחיו:"]

def words : List String := paragraph5 ++ paragraph6
abbrev single (total married : Nat) : Nat := total - married
abbrev hillelReleases (betrothedByMaamar : Bool) : Nat := if betrothedByMaamar then 3 else 0

theorem textualCase  :
    ((words.drop 1).take 8 = ["שלשה", "אחין", "שנים", "נשואים", "שתי", "אחיות", "ואחד", "מופנה"]) ∧
    (single 3 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 8 = ["מוציא", "את", "אשתו", "בגט", "ובחליצה", "ואשת", "אחיו", "בחליצה"]) ∧
    (hillelReleases true = 3 ∧ hillelReleases false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WoeForHisWifeAndHisBrothersWife
