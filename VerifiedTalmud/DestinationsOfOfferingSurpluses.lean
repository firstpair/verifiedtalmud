import VerifiedTalmud.Catalog
/-! 2:4:1. The domain consists of the listed categories and their destinations. Ordinary funds already have ordinary status. Distinguish the fund for Nazirites as a group from the balance for one Nazirite. The Passover balance goes to peace offerings. -/
namespace Talmud.DestinationsOfOfferingSurpluses
open Catalog

def words : List String := ["משנה:", "מוֹתַר", "שְׁקָלִים", "חוּלִין.", "מוֹתַר", "עֲשִׂירִית", "הָאֵיפָה", "מוֹתַר", "קִינֵּי", "זָבִים", "קִינֵּי", "זָבוֹת", "קִינֵּי", "יוֹלְדוֹת", "חַטָּאוֹת", "וַאֲשָׁמוֹת", "מוֹתָרָן", "נְדָבָה.", "זֶה", "הַכְּלָל", "כָּל", "שֶׁהוּא", "בָּא", "לְשֵׁם", "חֵטּ", "ומִשֵּׁם", "אַשְׁמָה", "מוֹתָרָן", "נְדָבָה.", "מוֹתַר", "עוֹלָה", "לָעוֹלָה.", "מוֹתַר", "מִנְחָה", "לַמִּנְחָה.", "מוֹתַר", "שְׁלָמִים", "לַשְּׁלָמִים.", "מוֹתַר", "פֶּסַח", "לַשְּׁלָמִים.", "מוֹתַר", "נְזִירִים", "לַנְּזִירִים.", "מוֹתַר", "נָזִיר", "לַנְּדָבָה."]

inductive Fund1194 where
  | shekels | tenth | nests | sin | guilt | burnt | meal | peace | passover | nazirs | nazir | ordinary | gift
  deriving DecidableEq
open Fund1194
abbrev route1194 : Fund1194 → Fund1194
  | shekels => ordinary
  | tenth | nests | sin | guilt | nazir => gift
  | passover => peace
  | x => x

theorem textualCase (x : Fund1194) :
    ((words.drop 1).take 3 = ["מוֹתַר", "שְׁקָלִים", "חוּלִין."] ∧
     (words.drop 14).take 4 = ["חַטָּאוֹת", "וַאֲשָׁמוֹת", "מוֹתָרָן", "נְדָבָה."]) ∧
    (route1194 x = ordinary ↔ x = shekels ∨ x = ordinary) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence  :
    ((words.drop 38).take 9 = ["מוֹתַר", "פֶּסַח", "לַשְּׁלָמִים.", "מוֹתַר", "נְזִירִים", "לַנְּזִירִים.", "מוֹתַר", "נָזִיר", "לַנְּדָבָה."]) ∧
    (route1194 nazirs = nazirs ∧ route1194 nazir = gift ∧ route1194 passover = route1194 peace ∧ route1194 nazirs ≠ route1194 nazir) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DestinationsOfOfferingSurpluses
