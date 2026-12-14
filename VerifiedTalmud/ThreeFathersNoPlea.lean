import VerifiedTalmud.Catalog
/-! 89b:2–3. In time to come Israel is sent to the patriarchs to be rebuked. The flags record the sending and the rebuke. Each flag records that the patriarch asked for mercy. The reply denies it of Abraham, Isaac and Jacob alike. -/
namespace Talmud.ThreeFathersNoPlea
open Catalog

def paragraph2 : List String := ["מנין", "שקושרין", "לשון", "של", "זהורית", "וכו':", "כשנים", "כשני", "מיבעי", "ליה", "א\"ר", "יצחק", "אמר", "להם", "הקב\"ה", "לישראל", "אם", "יהיו", "חטאיכם", "כשנים", "הללו", "שסדורות", "ובאות", "מששת", "ימי", "בראשית", "ועד", "עכשיו", "כשלג", "ילבינו:", "דרש", "רבא", "מאי", "דכתיב", "(ישעיה", "א,", "יח)", "לכו", "נא", "ונוכחה", "יאמר", "ה'", "לכו", "נא", "בואו", "נא", "מיבעי", "ליה", "יאמר", "ה'", "אמר", "ה'", "מיבעי", "ליה", "לעתיד", "לבא", "יאמר", "להם", "הקב\"ה", "לישראל", "לכו", "נא", "אצל", "אבותיכם", "ויוכיחו", "אתכם"]
def paragraph3 : List String := ["ויאמרו", "לפניו", "רבש\"ע", "אצל", "מי", "נלך", "אצל", "אברהם", "שאמרת", "לו", "(בראשית", "טו,", "יג)", "ידוע", "תדע", "ולא", "בקש", "רחמים", "עלינו", "אצל", "יצחק", "שבירך", "את", "עשו", "(שם", "כז,", "מ)", "והיה", "כאשר", "תריד", "ולא", "בקש", "רחמים", "עלינו", "אצל", "יעקב", "שאמרת", "לו", "(שם", "מו,", "ד)", "אנכי", "ארד", "עמך", "מצרימה", "ולא", "בקש", "רחמים", "עלינו", "אצל", "מי", "נלך", "עכשיו", "יאמר", "ה'", "אמר", "להן", "הקב\"ה", "הואיל", "ותליתם", "עצמכם", "בי", "אם", "יהיו", "חטאיכם", "כשנים", "כשלג", "ילבינו:"]

def words : List String := paragraph2 ++ paragraph3
abbrev rebuke (sentToFathers fathersRebuke : Bool) := sentToFathers && fathersRebuke
abbrev advocate (abrahamAsked isaacAsked jacobAsked : Bool) := abrahamAsked || isaacAsked || jacobAsked

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 30).take 2 = ["דרש", "רבא"]) else
  if p = «abraham» then decide ((words.drop 72).take 2 = ["אצל", "אברהם"]) else
  if p = «isaac» then decide ((words.drop 85).take 2 = ["אצל", "יצחק"]) else
  if p = «jacob» then decide ((words.drop 100).take 2 = ["אצל", "יעקב"]) else
  if p = «esau» then decide ((words.drop 89).take 1 = ["עשו"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     inPassage «esau» = true ∧
     (words.drop 60).take 6 = ["לכו", "נא", "אצל", "אבותיכם", "ויוכיחו", "אתכם"]) ∧
    (rebuke s f = true ↔ s = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (a i j : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     inPassage «esau» = true ∧
     (words.drop 81).take 9 = ["ולא", "בקש", "רחמים", "עלינו", "אצל", "יצחק", "שבירך", "את", "עשו"] ∧
     (words.drop 124).take 4 = ["הואיל", "ותליתם", "עצמכם", "בי"]) ∧
    (advocate a i j = false ↔ a = false ∧ i = false ∧ j = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases i <;> cases j <;> decide

end Talmud.ThreeFathersNoPlea
