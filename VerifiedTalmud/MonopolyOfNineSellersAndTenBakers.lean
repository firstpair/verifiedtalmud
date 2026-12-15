import VerifiedTalmud.Catalog
/-! 5:4:3. Nine sellers buy from ten bakers. The House of Rebbi Yannai is a school, not a person, so no one is named. Eight buy from eight bakers and one buys from the remaining two, so all nine sellers and ten bakers are accounted for. -/
namespace Talmud.MonopolyOfNineSellersAndTenBakers
open Catalog

def words : List String := ["אֵי", "זֶהוּ", "מָנְפּוֹל.", "דְּבֵי", "רִבִּי", "יַנַּאי", "אָמְרֵי", "תִּשְׁעָה", "פְּלָטֵרִין", "וַעֲשָׂרָה", "נַחְתּוֹמִים", "תּוֹמָנְיָא", "מִן", "דְּתוֹמָנְיָא", "וְחַד", "מִן", "דִּתְרֵיי."]

abbrev sellers : Nat := 9
abbrev bakers : Nat := 10

theorem textualCase  :
    ((words.drop 7).take 4 = ["תִּשְׁעָה", "פְּלָטֵרִין", "וַעֲשָׂרָה", "נַחְתּוֹמִים"]) ∧
    (sellers + 1 = bakers) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 6 = ["תּוֹמָנְיָא", "מִן", "דְּתוֹמָנְיָא", "וְחַד", "מִן", "דִּתְרֵיי."]) ∧
    (8 + 1 = sellers ∧ 8 + 2 = bakers) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MonopolyOfNineSellersAndTenBakers
