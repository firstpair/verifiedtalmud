import VerifiedTalmud.Catalog
/-! 27a:27–28. The baraita says binding is a mitzva but an unbound lulav is fit; on Rabbi Yehuda’s view binding is required, so the baraita follows the Rabbis. The flags mark the Rabbis’ view and binding. Rabbi Yehuda is Rabbi Yehuda bar Ilai, the Tanna of the mishna. Because of “This is my God and I will beautify Him”: binding adorns the mitzva but is not indispensable; the flags mark beautification and indispensability. -/
namespace Talmud.BindingTheLulavToBeautify
open Catalog

def paragraph27 : List String := ["כמאן", "אזלא", "הא", "דתניא", "לולב", "מצוה", "לאוגדו", "ואם", "לא", "אגדו", "כשר", "כמאן", "אי", "כרבי", "יהודה", "לא", "אגדו", "אמאי", "כשר", "אי", "רבנן", "מאי", "מצוה"]
def paragraph28 : List String := ["לעולם", "רבנן", "ומאי", "מצוה", "משום", "(שמות", "טו,", "ב)", "זה", "אלי", "ואנוהו:"]

def words : List String := paragraph27 ++ paragraph28
abbrev fitUnbound (rabbisView bound : Bool) : Bool := bound || rabbisView
abbrev bindReason (beautify indispensable : Bool) : Bool := beautify && !indispensable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["ואם", "לא", "אגדו", "כשר"]) ∧
    (fitUnbound true false = true ∧ fitUnbound false false = false ∧ fitUnbound r true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 4 = ["לעולם", "רבנן", "ומאי", "מצוה"]) ∧
    (bindReason true false = true ∧ bindReason b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BindingTheLulavToBeautify
