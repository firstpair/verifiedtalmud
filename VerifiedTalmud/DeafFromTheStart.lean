import VerifiedTalmud.Catalog
/-! 1:1:6. A true flag marks one deaf from the start. One who became deaf later writes and others confirm his writing. The flags record hearing and speech. -/
namespace Talmud.DeafFromTheStart
open Catalog

def words : List String := ["תַּנֵּי", "חֵרֵשׁ", "שֶׁתָּרַם", "אֵין", "תְּרוּמָתוֹ", "תְרוּמָה.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "בְּמַה", "דְבָרִים", "אֲמוּרִים", "בְּשֶׁהָיָה", "חֵרֵשׁ", "מִתְּחִילָּתוֹ.", "אֲבָל", "אִם", "הָיָה", "פִּיקֵּחַ", "וְנִתְחָרֵשׁ", "כּוֹתֵב", "וַאֲחֵרִים", "מְקַיְימִין", "כְּתַב", "יָדוֹ.", "שׁוֹמֵעַ", "וְאֵינוֹ", "מְדַבֵּר", "הֲרֵי", "הוּא", "כְפִּיקֵּחַ."]

abbrev void (fromStart : Bool) := fromStart
abbrev competent (hears _speaks : Bool) := hears

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 8).take 3 = ["שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 11).take 6 = ["בְּמַה", "דְבָרִים", "אֲמוּרִים", "בְּשֶׁהָיָה", "חֵרֵשׁ", "מִתְּחִילָּתוֹ."]) ∧
    (void f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 27).take 6 = ["שׁוֹמֵעַ", "וְאֵינוֹ", "מְדַבֵּר", "הֲרֵי", "הוּא", "כְפִּיקֵּחַ."]) ∧
    (competent true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DeafFromTheStart
