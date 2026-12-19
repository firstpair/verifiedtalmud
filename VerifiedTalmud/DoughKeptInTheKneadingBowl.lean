import VerifiedTalmud.Catalog
/-! 45a:11–12. Compare the two placements of Rav Yehuda’s report from Shmuel. The first limits removal to an olive-bulk not used for reinforcement. The second limits exemption to a smaller reinforcing patch. Treat insistence on removal and wanting the dough to remain as opposites. For a fixed size, changing that preference can reverse interposition. Compare with the mishna’s initial size rule before the qualifications. -/
namespace Talmud.DoughKeptInTheKneadingBowl
open Catalog

def paragraph11 : List String := ["מתני׳", "בצק", "שבסידקי", "עריבה", "אם", "יש", "כזית", "במקום", "אחד", "חייב", "לבער", "ואם", "(לא)", "בטל", "במיעוטו"]
def paragraph12 : List String := ["וכן", "לענין", "הטומאה", "אם", "מקפיד", "עליו", "חוצץ", "ואם", "רוצה", "בקיומו", "הרי", "הוא", "כעריבה:"]

def words : List String := paragraph11 ++ paragraph12
def context45ap13 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "שמואל", "לא", "שנו", "אלא", "במקום", "שאין", "עשויין", "לחזק", "אבל", "במקום", "שעשויין", "לחזק", "אינו", "חייב", "לבער"]
def context45ap15 : List String := ["איכא", "דמתני", "לה", "אסיפא", "ואם", "לאו", "בטל", "במיעוטו", "אמר", "רב", "יהודה", "אמר", "שמואל", "לא", "שנו", "אלא", "במקום", "העשוי", "לחזק", "אבל", "במקום", "שאין", "עשוי", "לחזק", "חייב", "לבער", "מכלל", "דכזית", "אפילו", "במקום", "העשוי", "לחזק", "חייב", "לבער"]
def remove (latter olive reinforces : Bool) :=
  if latter then olive || !reinforces else olive && !reinforces
def separates (wanted : Bool) := !wanted
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context45ap13.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((context45ap13.drop 4).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (olive repair : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 10 = ["בצק", "שבסידקי", "עריבה", "אם", "יש", "כזית", "במקום", "אחד", "חייב", "לבער"] ∧
     (words.drop 13).take 2 = ["בטל", "במיעוטו"]) ∧
    (((context45ap13.drop 14).take 6 = ["במקום", "שעשויין", "לחזק", "אינו", "חייב", "לבער"] ∧ (context45ap15.drop 26).take 8 = ["מכלל", "דכזית", "אפילו", "במקום", "העשוי", "לחזק", "חייב", "לבער"]) ∧ (remove false olive repair ≠ remove true olive repair ↔ olive = repair)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases olive <;> cases repair <;> decide

theorem consequence (wanted olive : Bool) :
    ((words.drop 18).take 10 = ["אם", "מקפיד", "עליו", "חוצץ", "ואם", "רוצה", "בקיומו", "הרי", "הוא", "כעריבה:"]) ∧
    (separates wanted ≠ olive ↔ wanted = olive) := by
  refine ⟨by decide, ?_⟩
  cases wanted <;> cases olive <;> decide

end Talmud.DoughKeptInTheKneadingBowl
