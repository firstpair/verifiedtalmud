import VerifiedTalmud.Catalog
/-! 27a:3. Model Rabbi Eliezer’s explanation of exemption from immersion. The copper altar depends on the earth reading alone. Without a comparison that reading does not yet reach the golden altar. Use the plural altars as the bridge. Its presence equates the outcomes, while its removal changes the second outcome only given the direct premise for the first. -/
namespace Talmud.HowTheGoldenAltarJoinsTheCopperOne
open Catalog

def words : List String := ["כל", "הכלים", "שבמקדש", "יש", "להם", "שניים", "כו':", "מזבח", "הנחושת", "דכתיב", "(שמות", "כ,", "כד)", "מזבח", "אדמה", "תעשה", "לי", "מזבח", "הזהב", "דכתיב", "(במדבר", "ג,", "לא)", "המנורה", "והמזבחות", "איתקוש", "מזבחות", "זה", "לזה:"]

def context26bp2 : List String := ["כל", "הכלים", "שהיו", "במקדש", "יש", "להם", "שניים", "ושלישים", "שאם", "נטמאו", "הראשונים", "יביאו", "שניים", "תחתיהן", "כל", "הכלים", "שהיו", "במקדש", "טעונין", "טבילה", "חוץ", "ממזבח", "הזהב", "ומזבח", "הנחשת", "מפני", "שהן", "כקרקע", "דברי", "ר\"א", "וחכ\"א", "מפני", "שהן", "מצופין:"]
def ground (earth joined gold : Bool) := earth && (!gold || joined)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context26bp2.drop 28).take 2 = ["דברי", "ר\"א"]) else
  false

theorem textualCase (earth : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 3 = ["מזבח", "הנחושת", "דכתיב"] ∧
     (words.drop 13).take 4 = ["מזבח", "אדמה", "תעשה", "לי"]) ∧
    (((context26bp2.drop 20).take 8 = ["חוץ", "ממזבח", "הזהב", "ומזבח", "הנחשת", "מפני", "שהן", "כקרקע"]) ∧ (ground earth false false = earth ∧ ground earth false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases earth <;> decide

theorem consequence (earth : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 3 = ["מזבח", "הזהב", "דכתיב"] ∧
     (words.drop 23).take 6 = ["המנורה", "והמזבחות", "איתקוש", "מזבחות", "זה", "לזה:"]) ∧
    (((context26bp2.drop 20).take 8 = ["חוץ", "ממזבח", "הזהב", "ומזבח", "הנחשת", "מפני", "שהן", "כקרקע"]) ∧ (ground earth true true = ground earth true false ∧ (ground earth true true ≠ ground earth false true ↔ earth = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases earth <;> decide

end Talmud.HowTheGoldenAltarJoinsTheCopperOne
