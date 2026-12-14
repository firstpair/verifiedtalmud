import VerifiedTalmud.Catalog
/-! 3a:10. The first flag marks one who prepared, the second that it is Shabbat. As food on Shabbat comes only from preparation on its eve, reward in the World-to-Come comes only from deeds in this world. The first flag marks the World-to-Come, the second a light mitzva. There no new command is given except the light mitzva of the sukka. -/
namespace Talmud.FoolsAskForTheTorahAgain
open Catalog

def words : List String := ["אמרו", "לפניו", "רבש\"ע", "תנה", "לנו", "מראש", "ונעשנה", "אמר", "להן", "הקב\"ה", "שוטים", "שבעולם", "מי", "שטרח", "בערב", "שבת", "יאכל", "בשבת", "מי", "שלא", "טרח", "בערב", "שבת", "מהיכן", "יאכל", "בשבת", "אלא", "אף", "על", "פי", "כן", "מצוה", "קלה", "יש", "לי", "וסוכה", "שמה", "לכו", "ועשו", "אותה"]

abbrev eatsOnShabbat (prepared isShabbat : Bool) : Bool := !isShabbat || prepared
abbrev offered (worldToCome lightMitzva : Bool) : Bool := !worldToCome || lightMitzva

theorem textualCase (p : Bool) :
    ((words.drop 12).take 6 = ["מי", "שטרח", "בערב", "שבת", "יאכל", "בשבת"]) ∧
    (eatsOnShabbat p true = p ∧ eatsOnShabbat p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (l : Bool) :
    ((words.drop 31).take 6 = ["מצוה", "קלה", "יש", "לי", "וסוכה", "שמה"]) ∧
    (offered true true = true ∧ offered true false = false ∧ offered false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.FoolsAskForTheTorahAgain
