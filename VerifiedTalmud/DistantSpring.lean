import VerifiedTalmud.Catalog
/-! 3:5:4–5. The first flag marks a distant spring, the second a distinguished person. A distinguished person is treated like the case of a distant spring. -/
namespace Talmud.DistantSpring
open Catalog

def paragraph4 : List String := ["רִבִּי", "זְבַדְיָה", "בְּרֵיהּ", "דְּרִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "בְשֵׁם", "רִבִּי", "יוֹנָה", "עִיר", "שֶׁמַּעֲיַינָּהּ", "רָחוֹק", "הֲרֵי", "זֶה", "קוֹרֵא", "אֶת", "שְׁמַע", "וְיוֹרֵד", "וְטוֹבֵל", "וְעוֹלֶה", "וּמִתְפַּלֵּל.", "אִם", "הוּא", "אָדָם", "מְסוּיָים", "עָשׂוּ", "אוֹתוֹ", "כְּמַעֲיָין", "רָחוֹק."]
def paragraph5 : List String := ["פיסקא.", "וְאִם", "לָאו", "יִתְכַּסֶּה", "בַמַּיִם", "וְיִקְרָא.", "מַתְנִיתָא", "בַּעֲכוּרִין", "אֲבָל", "בִּצְלוּלִין", "אָסוּר.", "וְאִם", "הוּא", "יָכוֹל", "לַעֲכוֹר", "בְּרַגְלָיו", "יַעֲכוֹר."]

def words : List String := paragraph4 ++ paragraph5
abbrev readFirst (far distinguished : Bool) := far || distinguished

def inPassage (p : Person) : Bool :=
  if p = «rebbi-zevadiah-b-rebbi-jacob-b-zavdi» then decide ((words.drop 1).take 1 = ["זְבַדְיָה"]) else
  if p = «rabbi-yaakov-b-zavdi» then decide ((words.drop 4).take 3 = ["יַעֲקֹב", "בַּר", "זַבְדִּי"]) else
  if p = «rabbi-yonah» then decide ((words.drop 9).take 1 = ["יוֹנָה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rebbi-zevadiah-b-rebbi-jacob-b-zavdi» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 10).take 12 = ["עִיר", "שֶׁמַּעֲיַינָּהּ", "רָחוֹק", "הֲרֵי", "זֶה", "קוֹרֵא", "אֶת", "שְׁמַע", "וְיוֹרֵד", "וְטוֹבֵל", "וְעוֹלֶה", "וּמִתְפַּלֵּל."] ∧
     (words.drop 36).take 5 = ["מַתְנִיתָא", "בַּעֲכוּרִין", "אֲבָל", "בִּצְלוּלִין", "אָסוּר."]) ∧
    (readFirst true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (f d : Bool) :
    (inPassage «rebbi-zevadiah-b-rebbi-jacob-b-zavdi» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 22).take 8 = ["אִם", "הוּא", "אָדָם", "מְסוּיָים", "עָשׂוּ", "אוֹתוֹ", "כְּמַעֲיָין", "רָחוֹק."]) ∧
    (readFirst f d = false ↔ f = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

end Talmud.DistantSpring
