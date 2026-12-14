import VerifiedTalmud.Catalog
/-! 29a:6. The first flag marks the party who would defer as wretched, the second the other party; the one who is not wretched must give way to the wretched one. Rav Sheshet is blind and wretched (first flag); the angels are not (second flag false), so they must yield to him. -/
namespace Talmud.WretchedDoesNotYield
open Catalog

def words : List String := ["רב", "ששת", "הוה", "יתיב", "בבי", "כנישתא", "דשף", "ויתיב", "בנהרדעא", "אתיא", "שכינה]", "ולא", "נפק", "אתו", "מלאכי", "השרת", "וקא", "מבעתו", "ליה", "אמר", "לפניו", "רבש\"ע", "עלוב", "ושאינו", "עלוב", "מי", "נדחה", "מפני", "מי", "אמר", "להו", "שבקוהו"]

abbrev mustYield (selfWretched otherWretched : Bool) := !selfWretched && otherWretched
abbrev angelsLeave (sheshetWretched angelsWretched : Bool) := mustYield angelsWretched sheshetWretched

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 3 = ["רב", "ששת", "הוה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 22).take 7 = ["עלוב", "ושאינו", "עלוב", "מי", "נדחה", "מפני", "מי"]) ∧
    (mustYield false o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 29).take 3 = ["אמר", "להו", "שבקוהו"]) ∧
    (angelsLeave true a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WretchedDoesNotYield
