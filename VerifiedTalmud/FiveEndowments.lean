import VerifiedTalmud.Catalog
/-! 10a:10. Five figures in the baraita, in the order given. The catalog entries are distinct even though the motif is common. -/
namespace Talmud.FiveEndowments
open Catalog

def words : List String := ["שמשון", "בכחו", "שאול", "בצוארו", "אבשלום", "בשערו", "צדקיה", "בעיניו", "אסא", "ברגליו"]

def roster : List Person := [«samson»,«king-saul»,«absalom»,«zedekiah»,«asa»]
def traits : List String := [words[1]!,words[3]!,words[5]!,words[7]!,words[9]!]

theorem tally : roster.length = 5 ∧ words.length = 2 * roster.length ∧ roster.Nodup := by decide

theorem uniqueAttributes : traits.Nodup ∧ traits.length = roster.length := by decide

theorem recoverText : (List.zipWith (fun s t => [s,t]) ["שמשון","שאול","אבשלום","צדקיה","אסא"] traits).flatten = words := by decide

theorem lastTwo : (roster.zip traits).drop 3 = [(«zedekiah»,"בעיניו"),(«asa»,"ברגליו")] := by decide

end Talmud.FiveEndowments
