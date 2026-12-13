import VerifiedTalmud.Catalog
/-! 9:1:11. Use both public dignity and a temporary interval as conditions for invoking the permissive argument. Its result differs from a categorical prohibition only if both hold. Compare the stated temporary exception with a hypothetical unrestricted appeal to dignity. The latter adds only the continuing case with the same dignity interest. -/
namespace Talmud.ZeiraAndTheTemporaryExceptionInPublic
open Catalog

def words : List String := ["הֲרֵי", "שֶּׁהָיָה", "מְהַלֵּךְ", "בַּשּׁוּק", "וְנִמְצָא", "לָבוּשׁ", "כִּלְאַיִם", "תְּרֵין", "אֲמוֹרָאִין", "חַד", "אָמַר", "אָסוּר", "וְחָרָנָה", "אָמַר", "מוּתָּר", "מָאן", "דְּאָמַר", "אָסוּר", "דְּבַר", "תּוֹרָה", "מָאן", "דְּאָמַר", "מוּתָּר", "כְּהַהִיא", "דְּאָמַר", "רִבִּי", "זְעִירָא", "גָּדוֹל", "כְּבוֹד", "הָרַבִּים", "שֶׁהוּא", "דוֹחֶה", "אֶת", "הַמִּצְוָה", "בְלֹא", "תַעֲשֶׂה", "שָׁעָה", "אַחַת."]

def appeal (publicDignity temporary : Bool) := publicDignity && temporary

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 25).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem textualCase (d t : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 9).take 6 = ["חַד", "אָמַר", "אָסוּר", "וְחָרָנָה", "אָמַר", "מוּתָּר"] ∧
     (words.drop 27).take 3 = ["גָּדוֹל", "כְּבוֹד", "הָרַבִּים"] ∧
     (words.drop 36).take 2 = ["שָׁעָה", "אַחַת."]) ∧
    (appeal d t ≠ false ↔ d = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> decide

theorem consequence (d t : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 15).take 5 = ["מָאן", "דְּאָמַר", "אָסוּר", "דְּבַר", "תּוֹרָה"] ∧
     (words.drop 20).take 3 = ["מָאן", "דְּאָמַר", "מוּתָּר"] ∧
     (words.drop 30).take 8 = ["שֶׁהוּא", "דוֹחֶה", "אֶת", "הַמִּצְוָה", "בְלֹא", "תַעֲשֶׂה", "שָׁעָה", "אַחַת."]) ∧
    (d ≠ appeal d t ↔ d = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> decide

end Talmud.ZeiraAndTheTemporaryExceptionInPublic
