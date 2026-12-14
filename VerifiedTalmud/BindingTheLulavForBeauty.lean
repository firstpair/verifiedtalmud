import VerifiedTalmud.Catalog
/-! 11b:13. The first flag selects Rabbi Yehuda’s view, which requires binding; the second marks a bound lulav. On the Rabbis’ view an unbound lulav is fit. Rabbi Yehuda is the Tanna Rabbi Yehuda bar Il’ai. The first flag marks a legal requirement, the second the duty to beautify mitzvot. The Rabbis do not require binding, so the mitzva rests on “This is my God and I will glorify Him.” -/
namespace Talmud.BindingTheLulavForBeauty
open Catalog

def words : List String := ["כמאן", "אזלא", "הא", "דתניא", "לולב", "מצוה", "לאוגדו", "ואם", "לא", "אגדו", "כשר", "אי", "ר'", "יהודה", "כי", "לא", "אגדו", "אמאי", "כשר", "אי", "רבנן", "אמאי", "מצוה", "לעולם", "רבנן", "היא", "ומשום", "שנאמר", "(שמות", "טו,", "ב)", "זה", "אלי", "ואנוהו", "התנאה", "לפניו", "במצות:"]

abbrev fitUnbound (yehudaView bound : Bool) := bound || !yehudaView
abbrev mitzvaToBind (requiredByLaw beautify : Bool) := requiredByLaw || beautify

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 6 = ["אי", "ר'", "יהודה", "כי", "לא", "אגדו"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["ואם", "לא", "אגדו", "כשר"]) ∧
    (fitUnbound false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 5 = ["זה", "אלי", "ואנוהו", "התנאה", "לפניו"]) ∧
    (mitzvaToBind false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BindingTheLulavForBeauty
