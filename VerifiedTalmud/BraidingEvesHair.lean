import VerifiedTalmud.Catalog
/-! 61a:16–17. The flags mark the view that Eve was made from a tail and Rabbi Shimon ben Menasya’s reading of “built” as braiding. For the tail view, building fits plainly. Rabbi Shimon ben Menasya: God braided Eve’s hair and brought her to Adam, for in the coastal towns braiding is called building. -/
namespace Talmud.BraidingEvesHair
open Catalog

def paragraph16 : List String := ["בשלמא", "למ\"ד", "זנב", "היינו", "דכתיב", "ויבן", "אלא", "למ\"ד", "פרצוף", "מאי", "ויבן"]
def paragraph17 : List String := ["לכדר\"ש", "בן", "מנסיא", "דדרש", "ר\"ש", "בן", "מנסיא", "מאי", "דכתיב", "ויבן", "ה'", "את", "הצלע", "מלמד", "שקלעה", "הקב\"ה", "לחוה", "והביאה", "לאדם", "הראשון", "שכן", "בכרכי", "הים", "קורין", "לקליעתא", "בנייתא"]

def words : List String := paragraph16 ++ paragraph17
abbrev explainsBuilt (tail braiding : Bool) : Bool := tail || braiding

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 12).take 2 = ["בן", "מנסיא"]) else
  if p = «eve» then decide ((words.drop 27).take 1 = ["לחוה"]) else
  if p = «adam» then decide ((words.drop 29).take 1 = ["לאדם"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     inPassage «eve» = true ∧
     inPassage «adam» = true ∧
     (words.drop 3).take 3 = ["היינו", "דכתיב", "ויבן"]) ∧
    (explainsBuilt true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     inPassage «eve» = true ∧
     inPassage «adam» = true ∧
     (words.drop 31).take 6 = ["שכן", "בכרכי", "הים", "קורין", "לקליעתא", "בנייתא"]) ∧
    (explainsBuilt false true = true ∧ explainsBuilt t false = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BraidingEvesHair
