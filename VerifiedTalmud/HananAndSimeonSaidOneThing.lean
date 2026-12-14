import VerifiedTalmud.Catalog
/-! 7:7:7. The first flag marks that practice follows Ḥanan, the second that the two said the same thing. Together they carry the practice to Rebbi Simeon. Rebbi Simeon of the Mishnah is taken as Rabbi Shimon bar Yoḥai; Ḥanan is not named, since the catalog has several men of that name. The flags are as before; the inference to Rebbi Simeon rests on practice following Ḥanan. -/
namespace Talmud.HananAndSimeonSaidOneThing
open Catalog

def words : List String := ["אַשְׁכָּחַ", "תֵימַר.", "חָנָן", "וְרִבִּי", "שִׁמְעוֹן", "שְׁנֵיהֶן", "אָמְרוּ", "דָבָר", "אֶחָד.", "הֵיךְ", "מַה", "דְתֵימַר.", "הֲלָכָה", "כְחָנָן.", "וְדִכְוָותָהּ", "הֲלָכָה", "כְרִבִּי", "שִׁמְעוֹן."]

abbrev followsSimeon (followsHanan sameRule : Bool) := followsHanan && sameRule

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 3 = ["חָנָן", "וְרִבִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 7 = ["חָנָן", "וְרִבִּי", "שִׁמְעוֹן", "שְׁנֵיהֶן", "אָמְרוּ", "דָבָר", "אֶחָד."]) ∧
    (followsSimeon true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 6 = ["הֲלָכָה", "כְחָנָן.", "וְדִכְוָותָהּ", "הֲלָכָה", "כְרִבִּי", "שִׁמְעוֹן."]) ∧
    (followsSimeon f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HananAndSimeonSaidOneThing
