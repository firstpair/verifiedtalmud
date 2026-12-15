import VerifiedTalmud.Catalog
/-! 103b:1–2. The first flag marks that he calls upon God, the second that he desired Him. “Because he has desired Me, I will deliver him; he shall call upon Me and I will answer him.” The first flag marks one who became poor below, the second the suspended ayin that turns reshaim into rashim. Once a person becomes poor below, he becomes poor above. -/
namespace Talmud.SuspendedAyinOfTheWicked
open Catalog

def paragraph1 : List String := ["(תהלים", "צא,", "יד)", "כי", "בי", "חשק", "ואפלטהו", "אשגבהו", "כי", "ידע", "שמי", "יקראני", "ואענהו", "עמו", "אנכי", "בצרה", "אחלצהו", "ואכבדהו", "אורך", "ימים", "אשביעהו", "ואראהו", "בישועתי"]
def paragraph2 : List String := ["אמר", "ר\"ש", "בן", "לקיש", "מאי", "דכתיב", "(איוב", "לח,", "טו)", "וימנע", "מרשעים", "אורם", "וזרוע", "רמה", "תשבר", "מפני", "מה", "עי\"ן", "של", "רשעים", "תלויה", "כיון", "שנעשה", "אדם", "רש", "מלמטה", "נעשה", "רש", "מלמעלה"]

def words : List String := paragraph1 ++ paragraph2
abbrev answered (calls desired : Bool) : Bool := calls && desired
abbrev poorAbove (poorBelow suspendedAyin : Bool) : Bool := poorBelow && suspendedAyin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 25).take 2 = ["בן", "לקיש"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 4 = ["כי", "בי", "חשק", "ואפלטהו"]) ∧
    (answered true d = d ∧ answered false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 44).take 8 = ["כיון", "שנעשה", "אדם", "רש", "מלמטה", "נעשה", "רש", "מלמעלה"]) ∧
    (poorAbove p true = p ∧ poorAbove p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SuspendedAyinOfTheWicked
