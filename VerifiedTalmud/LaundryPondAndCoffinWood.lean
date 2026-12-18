import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8b:5–6. The baraita names the two separately. The model treats the two terms as distinct when they refer to ponds of different sizes. The first Tanna permits only planks sawn before the Festival; Rabban Shimon ben Gamliel also permits bringing wood and sawing it discreetly at home. -/
namespace Talmud.LaundryPondAndCoffinWood
open Catalog

def paragraph5 : List String := ["ועושין", "נברכת", "כו':", "מאי", "נברכת", "אמר", "רב", "יהודה", "זו", "בקיע", "והתניא", "הנברכת", "והבקיע", "אמר", "אביי", "ואיתימא", "רב", "כהנא", "גיהא", "ובר", "גיהא:"]
def paragraph6 : List String := ["וארון", "עם", "המת", "בחצר:", "תנינא", "להא", "דתנו", "רבנן", "עושין", "כל", "צורכי", "המת", "גוזזין", "לו", "שערו", "ומכבסין", "לו", "כסותו", "ועושין", "לו", "ארון", "מנסרין", "המנוסרין", "מערב", "יו\"ט", "רבן", "שמעון", "בן", "גמליאל", "אומר", "אף", "מביאין", "עצים", "ומנסרן", "בצינעא", "בתוך", "ביתו:"]

def words : List String := paragraph5 ++ paragraph6
abbrev distinctItems (namedSeparately sameThing : Bool) := namedSeparately && !sameThing
abbrev maySawFirst (preSawn _atHome : Bool) := preSawn
abbrev maySawRsbg (preSawn atHome : Bool) := preSawn || atHome

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «abaye» then decide ((words.drop 13).take 2 = ["אמר", "אביי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 46).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph5.drop 16).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 10).take 3 = ["והתניא", "הנברכת", "והבקיע"]) ∧
    (distinctItems true s = !s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 46).take 10 = ["רבן", "שמעון", "בן", "גמליאל", "אומר", "אף", "מביאין", "עצים", "ומנסרן", "בצינעא"]) ∧
    (maySawRsbg false true = true ∧ maySawFirst false h = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LaundryPondAndCoffinWood
