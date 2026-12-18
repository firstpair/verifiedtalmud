import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 15b:2–3. The first flag marks seeing Mordecai sitting at the king’s gate, the second the treasures engraved on Haman’s heart. Whatever his treasures, the sight of Mordecai left him unsatisfied. Rabbi Ḥanina (as cited by Rabbi Elazar) reads “to the residue of His people” as those who make themselves like leftovers: the crown is for the righteous who are humble. -/
namespace Talmud.NothingWorthWhileMordecaiSits
open Catalog

def paragraph2 : List String := ["וכל", "זה", "איננו", "שוה", "לי", "מלמד", "שכל", "גנזיו", "של", "אותו", "רשע", "חקוקין", "על", "לבו", "ובשעה", "שרואה", "את", "מרדכי", "יושב", "בשער", "המלך", "אמר", "כל", "זה", "איננו", "שוה", "לי"]
def paragraph3 : List String := ["ואמר", "ר'", "אלעזר", "אמר", "רבי", "חנינא", "עתיד", "הקב\"ה", "להיות", "עטרה", "בראש", "כל", "צדיק", "וצדיק", "שנאמר", "(ישעיהו", "כח,", "ה)", "ביום", "ההוא", "יהיה", "ה'", "צבאות", "לעטרת", "צבי", "[וגו']", "מאי", "לעטרת", "צבי", "ולצפירת", "תפארה", "לעושין", "צביונו", "ולמצפין", "תפארתו", "יכול", "לכל", "ת\"ל", "לשאר", "עמו", "למי", "שמשים", "עצמו", "כשירים"]

def words : List String := paragraph2 ++ paragraph3
abbrev satisfied (seesMordecai hasTreasures : Bool) : Bool := !seesMordecai && hasTreasures
abbrev crowned (righteous humble : Bool) : Bool := righteous && humble

def inPassage (p : Person) : Bool :=
  if p = «mordekhai» then decide ((words.drop 16).take 2 = ["את", "מרדכי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 30).take 3 = ["אמר", "רבי", "חנינא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «haman» then decide ((paragraph2.drop 9).take 2 = ["אותו", "רשע"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((paragraph3.drop 1).take 2 = ["ר'", "אלעזר"]) else
  if p = «isaiah» then decide ((paragraph3.drop 15).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (t : Bool) :
    (participant «haman» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «isaiah» = true) ∧
    ((inPassage «mordekhai» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 22).take 5 = ["כל", "זה", "איננו", "שוה", "לי"]) ∧
    (satisfied true t = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (participant «haman» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «isaiah» = true) ∧
    ((inPassage «mordekhai» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 67).take 4 = ["למי", "שמשים", "עצמו", "כשירים"]) ∧
    (crowned true true = true ∧ crowned true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NothingWorthWhileMordecaiSits
