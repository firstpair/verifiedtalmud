import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5:2:3. Index the servant and Torah reader versions by a Boolean. Both concern the named traveler. The second and third fields record ascent and keeping Sabbath in the Temple. Read the final Aramaic clause as resting at home. -/
namespace Talmud.NukaiAndTwoSabbathAccounts
open Catalog

def words : List String := ["הָדָא", "פְלִיגָא", "עַל", "נֻקַּיי.", "נֻקַּיי", "הֲוָה", "שַׁמָּשׁ", "בְּמִגְדָּל", "צְבָעִיָיה.", "בְּכָל", "עֶרוּבָת", "שׁוּבָא", "מִן", "דַּהֲוָה", "עֲבִיד", "קַנְדֵילוֹי", "הֲוָה", "סְלִיק", "שָׁבַת", "בְּבֵית", "מִקְדְּשָׁא", "וְנָחִית", "וּמַדְלִיק", "לוֹן.", "וְאִית", "דְּאָמְרִין", "סַפָר", "הֲוָה.", "בְּכָל", "עֶרוּבָת", "שׁוּבְתָא", "הֲוָה", "סְלַק", "פָּשַׁט", "סִדְרוֹי", "לְבֵית", "הַמִּקְדָּשׁ", "וְנָחִית", "שָׁבִית", "בְּבֵייתֵיהּ."]

abbrev account (reader : Bool) := («nukai-of-magdala», true, !reader)

def inPassage (p : Person) : Bool :=
  if p = «nukai-of-magdala» then decide ((words.drop 4).take 1 = ["נֻקַּיי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «nukai-of-magdala» = true ∧
     (words.drop 4).take 5 = ["נֻקַּיי", "הֲוָה", "שַׁמָּשׁ", "בְּמִגְדָּל", "צְבָעִיָיה."] ∧
     (words.drop 24).take 4 = ["וְאִית", "דְּאָמְרִין", "סַפָר", "הֲוָה."]) ∧
    ((account r).1 = «nukai-of-magdala») := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «nukai-of-magdala» = true ∧
     (words.drop 16).take 5 = ["הֲוָה", "סְלִיק", "שָׁבַת", "בְּבֵית", "מִקְדְּשָׁא"] ∧
     (words.drop 31).take 9 = ["הֲוָה", "סְלַק", "פָּשַׁט", "סִדְרוֹי", "לְבֵית", "הַמִּקְדָּשׁ", "וְנָחִית", "שָׁבִית", "בְּבֵייתֵיהּ."]) ∧
    ((account r).2 = (true, false) ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.NukaiAndTwoSabbathAccounts
