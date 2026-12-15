import VerifiedTalmud.Catalog
/-! 19b:8–9. The first flag marks trees, the second the Sabbatical year. Cisterns, ditches and caves even in the Sabbatical year; trees only in the other years of the cycle. He sounds the alarm for trees and aftergrowth even in the Sabbatical year, since they sustain the poor. Rabban Shimon ben Gamliel is taken as the Usha-generation Tanna (II) of the baraita. -/
namespace Talmud.AlarmForTreesInTheSabbatical
open Catalog

def paragraph8 : List String := ["ת\"ר", "מתריעין", "על", "האילנות", "בשאר", "שני", "שבוע", "על", "הבורות", "ועל", "השיחין", "ועל", "המערות", "אפילו", "בשביעית", "רשב\"ג", "אומר", "אף", "על", "האילנות", "בשביעית", "מפני", "שיש", "בהן", "פרנסה", "לעניים"]
def paragraph9 : List String := ["תניא", "אידך", "מתריעין", "על", "האילנות", "בשאר", "שני", "שבוע", "על", "הבורות", "על", "השיחין", "ועל", "המערות", "אפילו", "בשביעית", "רבן", "שמעון", "בן", "גמליאל", "אומר", "אף", "על", "האילנות", "מתריעין", "על", "הספיחין", "בשביעית", "מפני", "שיש", "בהן", "פרנסה", "לעניים"]

def words : List String := paragraph8 ++ paragraph9
abbrev sound (trees sabbatical : Bool) : Bool := !trees || !sabbatical
abbrev soundRsg (trees sabbatical : Bool) : Bool := sound trees sabbatical || sabbatical

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 42).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 8 = ["על", "הבורות", "ועל", "השיחין", "ועל", "המערות", "אפילו", "בשביעית"]) ∧
    (sound false true = true ∧ sound true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 42).take 8 = ["רבן", "שמעון", "בן", "גמליאל", "אומר", "אף", "על", "האילנות"]) ∧
    (soundRsg true true = true ∧ sound true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlarmForTreesInTheSabbatical
