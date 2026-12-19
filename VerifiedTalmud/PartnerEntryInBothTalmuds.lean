import VerifiedTalmud.Catalog
import VerifiedTalmud.CourtyardUses
/-! 46a:1, 46a:4, 46a:6–8, 46a:9. Reuse the Jerusalem Nedarim 5:1 proof for the identical distinction. With the partners’ yard undivided Rabbi Eliezer ben Yaakov permits entry but none of the three continuing uses. Represent a qualifying retained interest by positive units without fixing the threshold disputed later. Zero and a qualifying share therefore yield different answers. Use the argument’s premise against compelling an involuntary recipient. Reading the person as the one who vowed fits the sale requirement. Rabba’s initial report of Ze’eiri on the next page and Rav Yosef’s correction put the dispute on opposite sides of the division threshold. Compare location of disagreement, not the outcome when all agree. -/
namespace Talmud.PartnerEntryInBothTalmuds
open Catalog

def paragraph1 : List String := ["ושניהם", "אסורים", "להעמיד", "ריחים", "ותנור", "ולגדל", "תרנגולים"]
def paragraph4 : List String := ["המודר", "הנאה", "מחבירו", "ויש", "לו", "מרחץ", "ובית", "הבד", "מושכרין", "בעיר", "אם", "יש", "לו", "בהן", "תפיסת", "יד", "אסור", "אין", "לו", "בהן", "תפיסת", "יד", "מותר"]
def paragraph6 : List String := ["גמ׳", "איבעיא", "להו", "בנדרו", "פליגי", "הדירו", "זה", "את", "זה", "מאי", "מי", "אמרינן", "בנדרו", "הוא", "דפליגי", "אבל", "בהדירו", "זה", "את", "זה", "מודו", "ליה", "רבנן", "לראב\"י", "דכי", "אנוסין", "דמו", "או", "דילמא", "אפילו", "בהדירו", "זה", "את", "זה", "פליגי", "רבנן"]
def paragraph7 : List String := ["ת\"ש", "היה", "אחד", "מהן", "מודר", "הנאה", "מחבירו", "ופליגי", "רבנן", "תני", "נדור", "מחבירו", "הנאה"]
def paragraph8 : List String := ["הכי", "נמי", "מסתברא", "דקתני", "סיפא", "וכופין", "את", "הנודר", "למכור", "את", "חלקו", "אי", "אמרת", "בשלמא", "דנדר", "הוא", "היינו", "דקתני", "כופין", "אלא", "אי", "אמרת", "דאדריה", "אמאי", "כופין", "אותו", "הא", "מינס", "אניס"]
def paragraph9 : List String := ["אמר", "רבה", "אמר", "זעירי"]

def words : List String := paragraph1 ++ paragraph4 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
def context45bp1 : List String := ["מתני׳", "השותפין", "שנדרו", "הנאה", "זה", "מזה", "אסורין", "ליכנס", "לחצר", "ר\"א", "בן", "יעקב", "אומר", "זה", "נכנס", "לתוך", "שלו", "וזה", "נכנס", "לתוך", "שלו"]
def context46ap9 : List String := ["אמר", "רבה", "אמר", "זעירי"]
def context46bp1 : List String := ["מחלוקת", "שיש", "בה", "כדי", "חלוקה", "אבל", "אין", "בה", "כדי", "חלוקה", "דברי", "הכל", "מותר"]
def context46bp3 : List String := ["אלא", "אמר", "רב", "יוסף", "אמר", "זעירי", "מחלוקת", "שאין", "בה", "כדי", "חלוקה", "אבל", "יש", "בה", "כדי", "חלוקה", "דברי", "הכל", "אסור"]
abbrev allowed := Talmud.CourtyardUses.access (some «rabbi-eliezer-b-yaakov-(i)») false
def benefit (retained : Nat) := decide (0 < retained)
def liableToSell (selfVow : Bool) := selfVow
def disputed (initial divisible : Bool) := initial == divisible
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-yaakov-(i)» then decide ((context45bp1.drop 9).take 8 = ["ר\"א", "בן", "יעקב", "אומר", "זה", "נכנס", "לתוך", "שלו"]) else
  if p = «rabbah-b-nachmani» then decide ((context46ap9.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «zeiri» then decide ((context46ap9.drop 2).take 2 = ["אמר", "זעירי"]) else
  false

theorem installations  :
    (inPassage «rabbi-eliezer-b-yaakov-(i)» = true ∧
     (words.drop 0).take 7 = ["ושניהם", "אסורים", "להעמיד", "ריחים", "ותנור", "ולגדל", "תרנגולים"]) ∧
    (allowed .enter ∧ ¬ allowed .mill ∧ ¬ allowed .oven ∧ ¬ allowed .hens) := by
  refine ⟨by decide, ?_⟩
  exact Talmud.CourtyardUses.useLimit

theorem leasedPress (n : Nat) :
    ((words.drop 17).take 7 = ["אם", "יש", "לו", "בהן", "תפיסת", "יד", "אסור"]) ∧
    (benefit n = true ↔ n ≠ 0) := by
  refine ⟨by decide, ?_⟩
  simp [benefit] <;> omega

theorem compelledSale  :
    ((words.drop 33).take 2 = ["בנדרו", "פליגי"] ∧
     (words.drop 75).take 4 = ["תני", "נדור", "מחבירו", "הנאה"] ∧
     (words.drop 105).take 3 = ["הא", "מינס", "אניס"]) ∧
    (liableToSell true ≠ liableToSell false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem divisibility (divisible : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 108).take 4 = ["אמר", "רבה", "אמר", "זעירי"]) ∧
    (((context46bp1.drop 0).take 5 = ["מחלוקת", "שיש", "בה", "כדי", "חלוקה"] ∧ (context46bp3.drop 6).take 5 = ["מחלוקת", "שאין", "בה", "כדי", "חלוקה"]) ∧ (disputed true divisible ≠ disputed false divisible)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases divisible <;> decide

end Talmud.PartnerEntryInBothTalmuds
