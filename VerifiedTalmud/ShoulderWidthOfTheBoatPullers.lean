import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 107b:14–16. The first flag marks trees on the bank, the second trees within the width of the pullers’ shoulders. Rav Natan bar Hoshaya cut sixteen cubits and was beaten by the people of Mashronya. The first flag marks that the others cut theirs, the second his own forest. -/
namespace Talmud.ShoulderWidthOfTheBoatPullers
open Catalog

def paragraph14 : List String := ["מכריז", "רבי", "אמי", "מלא", "כתפי", "נגדי", "בתרי", "עברי", "נהרא", "קוצו", "רב", "נתן", "בר", "הושעיא", "קץ", "שיתסר", "אמתא", "אתו", "עליה", "בני", "משרוניא", "דפנוהו", "הוא", "סבר", "כרשות", "הרבים", "ולא", "היא", "התם", "בעינן", "כולי", "האי", "הכא", "משום", "אמתוחי", "אשליהן", "הוא", "כמלא", "כתפי", "נגדי", "סגי"]
def paragraph15 : List String := ["רבה", "בר", "רב", "הונא", "הוה", "ליה", "ההוא", "אבא", "אגודא", "דנהרא", "אמרו", "ליה", "ניקוץ", "מר", "אמר", "להו", "קוצו", "עילאי", "ותתאי", "והדר", "ניקוץ", "אנא", "היכי", "עביד", "הכי", "והכתיב", "(צפניה", "ב,", "א)", "התקוששו", "וקשו", "ואמר", "ריש", "לקיש", "קשוט", "עצמך", "ואחר", "כך", "קשוט", "אחרים"]
def paragraph16 : List String := ["התם", "אבא", "דבי", "פרזק", "רופילא", "הוה", "ואמר", "אי", "קייצו", "קייצנא", "ואי", "לא", "קייצו", "אמאי", "איקוץ", "דאי", "ממתחי", "להו", "אשלייהו", "מסתגי", "להו"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev mustCut (onRiverbank withinShoulderWidth : Bool) := onRiverbank && withinShoulderWidth
abbrev cutsOwnForest (othersCut ownForest : Bool) := othersCut && ownForest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 3 = ["מכריז", "רבי", "אמי"]) else
  if p = «rebbi-nathan-b-hoshaiah» then decide ((words.drop 10).take 4 = ["רב", "נתן", "בר", "הושעיא"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 41).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 72).take 3 = ["ואמר", "ריש", "לקיש"]) else
  false


def participant (p : Person) : Bool :=
  if p = «zephaniah» then decide ((paragraph15.drop 26).take 1 = ["(צפניה"]) else
  if p = «parzak-the-vizier» then decide ((paragraph16.drop 3).take 2 = ["פרזק", "רופילא"]) else
  false

theorem textualCase (w : Bool) :
    (participant «zephaniah» = true ∧
     participant «parzak-the-vizier» = true) ∧
    ((inPassage «rabbi-ammi» = true ∧
     inPassage «rebbi-nathan-b-hoshaiah» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 7 = ["מלא", "כתפי", "נגדי", "בתרי", "עברי", "נהרא", "קוצו"]) ∧
    (mustCut true w = w)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c : Bool) :
    (participant «zephaniah» = true ∧
     participant «parzak-the-vizier» = true) ∧
    ((inPassage «rabbi-ammi» = true ∧
     inPassage «rebbi-nathan-b-hoshaiah» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 88).take 3 = ["אי", "קייצו", "קייצנא"]) ∧
    (cutsOwnForest c true = c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ShoulderWidthOfTheBoatPullers
