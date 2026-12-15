import VerifiedTalmud.Catalog
/-! 46a:11–12. The first flag marks that the hour needs a fence for the Torah, the second that the person deserves the punishment by Torah law. The court may punish even without the second, to make a fence. The teacher is Rabbi Eliezer ben Ya’akov, not linked because the catalog has two identical entries for him. The first flag marks riding a horse on Shabbat, the second the days of the Greeks. Riding is only rabbinically forbidden; he was stoned because the hour required it. -/
namespace Talmud.BeyondTheLetterOfTheLawInTheDaysOfTheGreeks
open Catalog

def paragraph11 : List String := ["תניא", "ר\"א", "בן", "יעקב", "אומר", "שמעתי", "שבית", "דין", "מכין", "ועונשין", "שלא", "מן", "התורה", "ולא", "לעבור", "על", "דברי", "תורה", "אלא", "כדי", "לעשות", "סייג", "לתורה"]
def paragraph12 : List String := ["ומעשה", "באחד", "שרכב", "על", "סוס", "בשבת", "בימי", "יונים", "והביאוהו", "לבית", "דין", "וסקלוהו", "לא", "מפני", "שראוי", "לכך", "אלא", "שהשעה", "צריכה", "לכך", "שוב", "מעשה", "באדם", "אחד", "שהטיח", "את", "אשתו", "תחת", "התאנה", "והביאוהו", "לבית", "דין", "והלקוהו", "לא", "מפני", "שראוי", "לכך", "אלא", "שהשעה", "צריכה", "לכך:"]

def words : List String := paragraph11 ++ paragraph12
abbrev courtPunishes (fenceForTorah deserved : Bool) : Bool := fenceForTorah || deserved
abbrev stoned (rodeHorseShabbat greekEra : Bool) : Bool := rodeHorseShabbat && greekEra

theorem textualCase (d : Bool) :
    ((words.drop 18).take 5 = ["אלא", "כדי", "לעשות", "סייג", "לתורה"]) ∧
    (courtPunishes true d = true ∧ courtPunishes false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (g : Bool) :
    ((words.drop 25).take 6 = ["שרכב", "על", "סוס", "בשבת", "בימי", "יונים"]) ∧
    (stoned true g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.BeyondTheLetterOfTheLawInTheDaysOfTheGreeks
