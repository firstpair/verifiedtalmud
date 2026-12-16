import VerifiedTalmud.Catalog
/-! 2:7:1. The preceding mishna at 2:6 names Rabban Gamliel and the parallel at Bavli Berakhot 16b identifies him in this account. Applying the rule without exception makes mourning sufficient to bar bathing. He invokes his exceptional sensitivity. Model the scope of that reply for this night only. It changes the ordinary result exactly where the mourning rule would otherwise apply. -/
namespace Talmud.TheFirstNightAndTheSensitiveMourner
open Catalog

def words : List String := ["משנה:", "רָחַץ", "לַיְלָה", "רִאשׁוֹן", "שֶׁמֵּתָה", "אִשְׁתּוֹ.", "אָמְרוּ", "לוֹ", "תַלְמִידָיו", "לִימַּדְתָּנוּ", "רַבֵּנוּ", "שֶׁאָבֵל", "אָסוּר", "לִרְחוֹץ.", "אָמַר", "לָהֶן", "אֵינִי", "כִשְׁאָר", "כָּל", "בְּנֵי", "אָדָם", "אִיסְטְנֵיס", "אָנִי."]

abbrev bars1014 (mourning exceptional : Bool) := mourning && !exceptional

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 14).take 2 = ["אָמַר", "לָהֶן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 1).take 5 = ["רָחַץ", "לַיְלָה", "רִאשׁוֹן", "שֶׁמֵּתָה", "אִשְׁתּוֹ."] ∧
     (words.drop 9).take 5 = ["לִימַּדְתָּנוּ", "רַבֵּנוּ", "שֶׁאָבֵל", "אָסוּר", "לִרְחוֹץ."]) ∧
    (bars1014 m false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 16).take 7 = ["אֵינִי", "כִשְׁאָר", "כָּל", "בְּנֵי", "אָדָם", "אִיסְטְנֵיס", "אָנִי."]) ∧
    (bars1014 m true ≠ bars1014 m false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheFirstNightAndTheSensitiveMourner
