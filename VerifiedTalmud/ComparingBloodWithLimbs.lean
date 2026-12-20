import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.DailyEqualityAndSacredPriority
/-! 89b:11, 89b:12–13, 89b:14–15, 89b:16–17, 89b:21, 89b:22–23, 89b:26–27. Use smaller numbers for earlier presentation. Two schedules preserve both within-category rules, one putting burnt blood first in the disputed pair and the other putting the portions first. Even put sin blood ahead of both. The remaining pair admits two orders without contradicting that comparison. Assume the sin offering’s portions take priority over those of the guilt offering. Precedence over the former implies precedence over the latter. The converse fails for ranks one, zero and two. Keep the two portions at fixed ranks. Reversing the blood order is still consistent with that same relation. Use the four kinds of bread against two to put thanks first within the shared rank on 89a. Doubling each old rank leaves room to do so without crossing either neighbor. The extra rites of peace offerings defeat the firstborn claim, while sanctity from birth then prevails against tithe. The refinement leaves these two comparisons intact. For the specified portions compare starting the restriction only after application with including the earlier time as for blood. The new case is departure before application. -/
namespace Talmud.ComparingBloodWithLimbs
open Catalog

def paragraph11 : List String := ["אדרבה", "מסיפא", "איברי", "עולה", "קודמין", "לאימורי", "חטאת", "איברי", "עולה", "הוא", "דקדמי", "לאימורי", "חטאת", "אבל", "דם", "עולה", "לא", "אלא", "מהא", "ליכא", "למשמע", "מינה:"]
def paragraph12 : List String := ["איבעיא", "להו", "דם", "עולה", "ודם", "אשם", "איזה", "מהן", "קודם", "דם", "עולה", "קודם", "דקאתי", "מכח", "כליל", "או", "דילמא", "דם", "אשם", "קודם", "(דקאתי", "מכח)", "דמכפר"]
def paragraph13 : List String := ["ת\"ש", "דם", "חטאת", "קודם", "לדם", "עולה", "אבל", "דם", "אשם", "לא"]
def paragraph14 : List String := ["בדין", "הוא", "דאיבעי", "למיתני", "דם", "אשם", "ואיידי", "דבעא", "למיתני", "סיפא", "איברי", "עולה", "קודמין", "לאימורי", "חטאת"]
def paragraph15 : List String := ["דאי", "תנא", "לאימורי", "אשם", "ה\"א", "לאימורי", "אשם", "הוא", "דקדמי", "לאימורי", "חטאת", "לא", "קדמי", "מש\"ה", "תנא", "חטאת"]
def paragraph16 : List String := ["ת\"ש", "חטאת", "קודם", "לאשם", "חטאת", "הוא", "דקדמה", "ליה", "לאשם", "אבל", "עולה", "לא", "מאי", "לאו", "דם"]
def paragraph17 : List String := ["לא", "אאימורים", "דיקא", "נמי", "דקתני", "מפני", "שדמה", "ניתן", "ש\"מ:"]
def paragraph21 : List String := ["איבעיא", "להו", "תודה", "ואיל", "נזיר", "איזה", "מהן", "קודם", "תודה", "קדמה", "שכן", "טעונה", "ד'", "מיני", "לחם", "או", "דילמא", "איל", "נזיר", "קודם", "שכן", "יש", "עמו", "דמים", "אחרים", "ת\"ש", "זו", "קודמת", "לזו", "שזו", "טעונה", "ד'", "מיני", "לחם", "וזו", "אינה", "טעונה", "אלא", "שני", "מיני", "לחם:"]
def paragraph22 : List String := ["השלמים", "קודמין", "לבכור", "כו':", "אדרבה", "בכור", "קודם", "שכן", "קדושתו", "מרחם", "ונאכל", "לכהנים", "אפ\"ה", "מצות", "יתירות", "עדיפי:"]
def paragraph23 : List String := ["הבכור", "קודם", "כו':", "אדרבה", "מעשר", "קודם", "שכן", "מקדש", "לפניו", "ולאחריו", "אפ\"ה", "קדושה", "מרחם", "עדיפא:"]
def paragraph26 : List String := ["בשלמא", "אימורין", "ליתנהו", "בעופות", "אלא", "דם", "מיהא", "איתיה", "אלא", "לאו", "קמ\"ל", "אימורין", "כי", "דמו"]
def paragraph27 : List String := ["מה", "דמו", "לפני", "זריקה", "אף", "אימורין", "קודם", "זריקה", "וקא", "קרי", "להו", "קדשי", "קדשים", "ומה", "דמו", "מיפסל", "ביוצא", "אף", "אימורין", "מיפסל", "ביוצא"]
def context89bp25 : List String := ["אמר", "רבינא", "בר", "שילא", "אימורי", "קדשים", "קלים", "שיצאו", "לפני", "זריקת", "דמים", "פסולין", "ותנא", "תונא", "מפני", "שהוא", "זבח", "וישנו", "קדשי", "קדשים", "דמיו", "ואימורין"]
def context89bp9 : List String := ["איבעיא", "להו", "דם", "עולה", "ואימורי", "חטאת", "איזה", "מהן", "קודם", "דם", "עולה", "קודם", "דקאתי", "מכח", "כליל", "או", "דילמא", "אימורי", "חטאת", "קודמין", "דקאתי", "מכח", "מכפר"]
def context89bp10 : List String := ["ת\"ש", "דם", "חטאת", "קודם", "לדם", "עולה", "דם", "חטאת", "הוא", "דקדים", "לדם", "עולה", "אבל", "אימורי", "חטאת", "לא"]
def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph26 ++ paragraph27

open DailyEqualityAndSacredPriority
def compatible (sinBlood burntBlood burntLimbs sinParts : Nat) : Prop :=
  sinBlood < burntBlood ∧ burntLimbs < sinParts
def refineRank (i : Item) := 2 * rank i + (if i = .nazir then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «ravina-b-sheila» then decide ((context89bp25.drop 1).take 3 = ["רבינא", "בר", "שילא"]) else
  false

theorem noCrossComparison :
    ((context89bp9.drop 2).take 4 = ["דם", "עולה", "ואימורי", "חטאת"] ∧
     (context89bp10.drop 1).take 5 = ["דם", "חטאת", "קודם", "לדם", "עולה"] ∧
     (words.drop 7).take 10 = ["איברי", "עולה", "הוא", "דקדמי", "לאימורי", "חטאת", "אבל", "דם", "עולה", "לא"] ∧
     (words.drop 19).take 3 = ["ליכא", "למשמע", "מינה:"]) ∧
    (∃ s b l p s2 b2 l2 p2 : Nat, compatible s b l p ∧ compatible s2 b2 l2 p2 ∧ b < p ∧ p2 < b2) := by
  refine ⟨by decide, ?_⟩
  exact ⟨0,1,2,3, 0,3,1,2, by unfold compatible; decide⟩

theorem aThirdBlood :
    ((words.drop 24).take 7 = ["דם", "עולה", "ודם", "אשם", "איזה", "מהן", "קודם"] ∧
     (words.drop 46).take 5 = ["דם", "חטאת", "קודם", "לדם", "עולה"]) ∧
    (∃ s b g b2 g2 : Nat, s < b ∧ s < g ∧ s < b2 ∧ s < g2 ∧ b < g ∧ g2 < b2) := by
  refine ⟨by decide, ?_⟩
  exact ⟨0,1,2,2,1, by decide⟩

theorem choiceOfExample (s g b : Nat) :
    ((words.drop 61).take 4 = ["ואיידי", "דבעא", "למיתני", "סיפא"] ∧
     (words.drop 79).take 4 = ["לאימורי", "חטאת", "לא", "קדמי"]) ∧
    (s < g → ((b < s → b < g) ∧ (1 < (2 : Nat) ∧ ¬1 < (0 : Nat)))) := by
  refine ⟨by decide, ?_⟩
  omega

theorem differentComponents :
    ((words.drop 87).take 3 = ["חטאת", "קודם", "לאשם"] ∧
     (words.drop 101).take 2 = ["לא", "אאימורים"]) ∧
    (∃ s g x y : Nat, s < g ∧ x < y ∧ (s,g,x,y) ≠ (s,g,y,x)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨0,1,2,3, by decide⟩

theorem breadBreaksTheTie :
    ((words.drop 112).take 6 = ["תודה", "ואיל", "נזיר", "איזה", "מהן", "קודם"] ∧
     (words.drop 139).take 12 = ["שזו", "טעונה", "ד'", "מיני", "לחם", "וזו", "אינה", "טעונה", "אלא", "שני", "מיני", "לחם:"]) ∧
    (rank .thanks = rank .nazir ∧ refineRank .guilt < refineRank .thanks ∧ refineRank .thanks < refineRank .nazir ∧ refineRank .nazir < refineRank .peace) := by
  refine ⟨by decide, ?_⟩
  decide

theorem competingConsiderations :
    ((words.drop 164).take 3 = ["מצות", "יתירות", "עדיפי:"] ∧
     (words.drop 178).take 3 = ["קדושה", "מרחם", "עדיפא:"]) ∧
    (refineRank .peace < refineRank .firstborn ∧ refineRank .firstborn < refineRank .tithe) := by
  refine ⟨by decide, ?_⟩
  decide

theorem portionsBeforeSprinkling (left applied : Bool) :
    (inPassage «ravina-b-sheila» = true ∧
     (context89bp25.drop 7).take 5 = ["שיצאו", "לפני", "זריקת", "דמים", "פסולין"] ∧
     (words.drop 192).take 3 = ["אימורין", "כי", "דמו"] ∧
     (words.drop 208).take 8 = ["ומה", "דמו", "מיפסל", "ביוצא", "אף", "אימורין", "מיפסל", "ביוצא"]) ∧
    ((left && applied) ≠ left ↔ left = true ∧ applied = false) := by
  refine ⟨by decide, ?_⟩
  cases left <;> cases applied <;> decide

end Talmud.ComparingBloodWithLimbs
