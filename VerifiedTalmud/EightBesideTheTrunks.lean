import VerifiedTalmud.Catalog
/-! 4:6:2. The numbers are the cubits named and the space of the trunks. The eight are counted apart from the space the trunks occupy. The numbers are as before. Likewise four apart from the trunks. -/
namespace Talmud.EightBesideTheTrunks
open Catalog

def words : List String := ["הלכה:", "אָמַר", "רִבִּי", "זְעִירָא", "שְׁמוֹנֶה", "חוּץ", "מִמָּקוֹם", "כָּרְתִּין.", "כְּמַה", "דְתֵימַר", "שְׁמוֹנֶה", "חוּץ", "מִמָּקוֹם", "כָּרְתִּין.", "וְדִכְוָותָהּ", "אַרְבַּע", "חוּץ", "מִמָּקוֹם", "כָּרְתִּין."]

abbrev width (cubits trunks : Nat) : Nat := cubits + trunks

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 3 = ["אָמַר", "רִבִּי", "זְעִירָא"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 1).take 5 = ["אָמַר", "רִבִּי", "זְעִירָא", "שְׁמוֹנֶה", "חוּץ"]) ∧
    (width 8 t = 8 + t) := by
  refine ⟨by decide, ?_⟩
  unfold width
  omega

theorem consequence (t : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 14).take 3 = ["וְדִכְוָותָהּ", "אַרְבַּע", "חוּץ"]) ∧
    (width 4 t = 4 + t) := by
  refine ⟨by decide, ?_⟩
  unfold width
  omega

end Talmud.EightBesideTheTrunks
