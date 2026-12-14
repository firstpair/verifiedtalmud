import VerifiedTalmud.Catalog
/-! 39b:12–13. The first flag says the tail was damaged in the bone, the second at the joint. Only damage in the bone and not at the joint counts. The first flag says the pouch was damaged, the second that it or the genitals were removed. Rabbi Elazar counts damage but not removal, and Rabbi Yosei ben HaMeshullam supports him with the young animal whose genitals a wolf took and which recovered. Rabbi Elazar of the Gemara is taken to be the Amora Rabbi Elazar ben Pedat. -/
namespace Talmud.DamagedPouchNotRemoved
open Catalog

def paragraph12 : List String := ["מתני׳", "נפגם", "הזובן", "העריה", "של", "נקבה", "במוקדשין", "נפגם", "הזנב", "מן", "העצם", "אבל", "לא", "מן", "הפרק", "או", "שראש", "זנב", "מפצל", "נקלפה", "העור", "והבשר", "והעצם", "נשאר", "או", "שיש", "בשר", "מחוליא", "לחוליא", "מלא", "אצבע:"]
def paragraph13 : List String := ["גמ׳", "א\"ר", "אלעזר", "נפגם", "ולא", "ניטל", "כיס", "ולא", "זכרות", "תניא", "נמי", "הכי", "נפגם", "ולא", "ניטל", "כיס", "ולא", "זכרות", "אמר", "רבי", "יוסי", "בן", "המשולם", "מעשה", "בעינבל", "אחד", "שנטלו", "זאב", "וחזר", "לאיתנו:"]

def words : List String := paragraph12 ++ paragraph13
abbrev tailBlemish (fromBone fromJoint : Bool) := fromBone && !fromJoint
abbrev pouchBlemish (damaged removed : Bool) := damaged && !removed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 32).take 3 = ["א\"ר", "אלעזר", "נפגם"]) else
  if p = «rabbi-yose-b-hameshullam» then decide ((words.drop 49).take 5 = ["אמר", "רבי", "יוסי", "בן", "המשולם"]) else
  false

theorem textualCase (b j : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 7).take 8 = ["נפגם", "הזנב", "מן", "העצם", "אבל", "לא", "מן", "הפרק"]) ∧
    (tailBlemish b j = true ↔ b = true ∧ j = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases j <;> decide

theorem consequence (d r : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 34).take 6 = ["נפגם", "ולא", "ניטל", "כיס", "ולא", "זכרות"]) ∧
    (pouchBlemish d r = true ↔ d = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.DamagedPouchNotRemoved
