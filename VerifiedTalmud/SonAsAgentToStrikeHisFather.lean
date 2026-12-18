import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 85b:2–3. The first flag marks the victim’s son, the second a victim who is an inciter to idolatry; Rabba bar Rav Huna cites the school of Rabbi Yishmael for the exception. The first flag marks cursing as opposed to striking, the second an act after the parent’s death; striking further requires a wound, not modeled here. -/
namespace Talmud.SonAsAgentToStrikeHisFather
open Catalog

def paragraph2 : List String := ["מאי", "הוה", "עלה", "אמר", "רבה", "בר", "רב", "הונא", "וכן", "תנא", "דבי", "רבי", "ישמעאל", "לכל", "אין", "הבן", "נעשה", "שליח", "לאביו", "להכותו", "ולקללו", "חוץ", "ממסית", "שהרי", "אמרה", "תורה", "(דברים", "יג,", "ט)", "לא", "תחמול", "ולא", "תכסה", "עליו:"]
def paragraph3 : List String := ["מתני׳", "המכה", "אביו", "ואמו", "אינו", "חייב", "עד", "שיעשה", "בהן", "חבורה", "זה", "חומר", "במקלל", "מבמכה", "שהמקלל", "לאחר", "מיתה", "חייב", "והמכה", "לאחר", "מיתה", "פטור:"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayActAsAgent (sonOfVictim victimIsInciter : Bool) := !sonOfVictim || victimIsInciter
abbrev liableAfterDeath (cursing afterDeath : Bool) := cursing || !afterDeath

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 4).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((paragraph2.drop 10).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (i : Bool) :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    ((inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 14).take 9 = ["אין", "הבן", "נעשה", "שליח", "לאביו", "להכותו", "ולקללו", "חוץ", "ממסית"]) ∧
    (mayActAsAgent true false = false ∧ mayActAsAgent true true = true ∧ mayActAsAgent false i = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (c : Bool) :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    ((inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 48).take 7 = ["שהמקלל", "לאחר", "מיתה", "חייב", "והמכה", "לאחר", "מיתה"]) ∧
    (liableAfterDeath true true = true ∧ liableAfterDeath false true = false ∧ liableAfterDeath c false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SonAsAgentToStrikeHisFather
