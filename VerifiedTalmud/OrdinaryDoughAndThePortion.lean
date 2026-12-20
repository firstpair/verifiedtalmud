import VerifiedTalmud.Catalog
/-! 61a:11, 61a:12, 61a:13. Test Rava’s account using Rabbi Meir’s description. A shared subject of purity can have different outcomes if the later stage introduces concern for the priestly portion. Restrict to the contrast of ordinary produce and ḥalla, holding any independent severe concern absent. A single purity rule now gives the two treatments in order. Follow the challenge across the page. The baraita distinguishes having work done there from doing it for the suspected person. Abaye’s reply supplies a priestly case with the more severe purity concern. -/
namespace Talmud.OrdinaryDoughAndThePortion
open Catalog

def paragraph11 : List String := ["והא", "מדקתני", "סיפא", "משתטיל", "את", "המים", "לא", "תגע", "עמה", "מכלל", "דרישא", "לאו", "בטומאה", "וטהרה", "עסקינן"]
def paragraph12 : List String := ["רישא", "וסיפא", "בטומאה", "וטהרה", "ורישא", "בטומאת", "חולין", "וסיפא", "בטומאת", "חלה"]
def paragraph13 : List String := ["ורמינהו"]
def context61ap10 : List String := ["רבא", "אמר", "הכא", "בעם", "הארץ", "דר\"מ", "וטומאה", "וטהרה", "דרבנן", "דתניא", "איזהו", "ע\"ה", "כל", "שאינו", "אוכל", "חוליו", "בטהרה", "דברי", "ר\"מ", "וחכ\"א", "כל", "שאינו", "מעשר", "פירותיו"]
def context61bp2 : List String := ["אמר", "אביי", "התם", "בכהן", "החשוד", "לאכול", "תרומה", "בטומאה", "עסקינן", "דהוה", "ליה", "טומאה", "דאורייתא"]
def context61bp1 : List String := ["טוחנין", "ומפקידין", "אצל", "אוכלי", "שביעית", "ואצל", "אוכלי", "פירותיהן", "בטומאה", "אבל", "לא", "לאוכלי", "שביעית", "ולא", "לאוכלי", "פירותיהן", "בטומאה"]
def words : List String := paragraph11 ++ paragraph12 ++ paragraph13

def block (portion severe : Bool) := portion || severe
def help (forOther severe : Bool) := !(forOther && severe)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context61ap10.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rabbi-meir» then decide ((context61ap10.drop 17).take 2 = ["דברי", "ר\"מ"]) else
  if p = «abaye» then decide ((context61bp2.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem inference (high : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 6 = ["משתטיל", "את", "המים", "לא", "תגע", "עמה"] ∧
     (words.drop 9).take 6 = ["מכלל", "דרישא", "לאו", "בטומאה", "וטהרה", "עסקינן"]) ∧
    (block false high ≠ block true high ↔ high = false) := by
  refine ⟨by decide, ?_⟩
  cases high <;> decide

theorem twoKinds :
    (inPassage «rava» = true ∧
     (words.drop 15).take 4 = ["רישא", "וסיפא", "בטומאה", "וטהרה"] ∧
     (words.drop 20).take 5 = ["בטומאת", "חולין", "וסיפא", "בטומאת", "חלה"]) ∧
    ([false,true].map (fun x => block x false) = [false,true]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem nextChallenge (severe : Bool) :
    (inPassage «abaye» = true ∧
     (context61bp1.drop 0).take 5 = ["טוחנין", "ומפקידין", "אצל", "אוכלי", "שביעית"] ∧
     (context61bp1.drop 9).take 4 = ["אבל", "לא", "לאוכלי", "שביעית"] ∧
     (words.drop 25).take 1 = ["ורמינהו"]) ∧
    (help false severe = true ∧ (help true severe ≠ help false severe ↔ severe = true)) := by
  refine ⟨by decide, ?_⟩
  cases severe <;> decide

end Talmud.OrdinaryDoughAndThePortion
